//! `alias`, `import` and `require`: the three forms that move a lexical scope
//! forward. A module body applies them to the namespace its definitions
//! capture, and a function body applies them to the namespace of the rest of
//! its block. One implementation serves both, so the two scopes cannot
//! disagree about what an import brings in.

use crate::ast::{ModuleTarget, VarCounter};
use crate::diag::{Diagnostic, codes};
use crate::modules::identity::ModuleName;
use crate::source::Span;

use super::code::SourceOwner;
use super::definition_time::is_evaluator_name;
use super::drive::{FactKey, JobEffects, emit_job_diagnostic};
use super::identity::{FunctionId, ModuleId};
use super::module_interface::{InterfaceCallableKind, InterfaceRequester, ModuleInterfaceCallable};
use super::namespace::{Namespace, NamespaceSymbol};
use super::quoted_expander::DirectedScope;
use super::quoted_surface::{AliasForm, CallableKind, Directive, ImportForm, ImportSelection};
use super::scope::ScopeSnapshot;
use super::world::World;
use fz_engine::FatalError;
use fz_runtime::module_name::ALIAS_ATOM_ROOT;
use fz_runtime::module_name::alias_spelling;

/// What a directive stands in, which says what is loaded when it applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DirectivePlace {
    /// Code a module's body runs while the module is being defined. Nothing the
    /// module defines is loaded until it ends.
    ModuleBody,
    /// A function's or macro's body. A module nested above it is loaded.
    FunctionBody,
}

impl DirectivePlace {
    /// Where the body of `function` stands. An evaluator's body is code the
    /// module's body runs.
    pub(crate) fn of_body(world: &World, function: FunctionId) -> Self {
        if is_evaluator_name(world.function_ref(function).name()) {
            Self::ModuleBody
        } else {
            Self::FunctionBody
        }
    }
}

/// A directive being applied to a namespace, with the world it reads and the
/// place it stands: the module whose scope it is, and the source it came from.
pub(crate) struct ScopeDirective<'a, T: crate::telemetry::Telemetry> {
    pub world: &'a mut World,
    pub telemetry: &'a T,
    pub current_module: ModuleId,
    pub source_owner: SourceOwner,
    pub place: DirectivePlace,
    /// The facts the application depends on.
    pub reads: &'a mut Vec<FactKey>,
    /// The namespace the directive applies to, and after `apply` the namespace it
    /// leaves.
    pub namespace: Namespace,
}

impl<T: crate::telemetry::Telemetry> ScopeDirective<'_, T> {
    /// Applies an `alias`, `import` or `require`. A module whose interface is
    /// not yet published blocks the application, and the effects say what to
    /// wait on.
    pub(crate) fn apply(&mut self, directive: &Directive) -> Result<Option<JobEffects>, FatalError> {
        match directive {
            Directive::Alias(alias) => self.apply_alias(alias).map(|()| None),
            Directive::Import(imports) => self.apply_each(imports, Self::apply_import),
            Directive::Require(requires) => self.apply_each(requires, Self::apply_require),
        }
    }

    /// Binds the module names an `alias` or `require` brings in, and nothing
    /// that waits for the module itself. An `import` binds no module name.
    pub(crate) fn bind_module_names(&mut self, directive: &Directive) -> Result<(), FatalError> {
        match directive {
            Directive::Alias(alias) => self.apply_alias(alias),
            Directive::Require(requires) => {
                for require in requires {
                    let module = self.world.resolve_module_target(self.namespace, &require.module);
                    self.bind_required_names(require, module)?;
                }
                Ok(())
            }
            Directive::Import(_) => Ok(()),
        }
    }

    fn bind_required_names(&mut self, import: &ImportForm, module: ModuleId) -> Result<(), FatalError> {
        self.bind_required_module_path(import, module);
        if let Some(name) = &import.as_name {
            self.refuse_renaming_the_root(name, import.span)?;
            self.bind_alias(name, module, import.expansion.as_ref());
        }
        Ok(())
    }

    fn apply_each(
        &mut self,
        forms: &[ImportForm],
        apply: fn(&mut Self, &ImportForm) -> Result<Option<JobEffects>, FatalError>,
    ) -> Result<Option<JobEffects>, FatalError> {
        for form in forms {
            if let Some(blocked) = apply(self, form)? {
                return Ok(Some(blocked));
            }
        }
        Ok(None)
    }

    /// Every path of a group is resolved before any is bound: the group is
    /// written in the scope above it.
    fn apply_alias(&mut self, alias: &AliasForm) -> Result<(), FatalError> {
        let modules = alias
            .bindings
            .iter()
            .map(|binding| self.world.resolve_module_target(self.namespace, &binding.module))
            .collect::<Vec<_>>();
        for (binding, module) in alias.bindings.iter().zip(modules) {
            let name = match &binding.as_name {
                Some(name) => name.clone(),
                None => self.inferred_alias(module, alias.span)?,
            };
            self.refuse_renaming_the_root(&name, alias.span)?;
            self.bind_alias(&name, module, alias.expansion.as_ref());
        }
        Ok(())
    }

    /// The name `alias` gives `module` when `as:` gives none: its last segment.
    /// A module whose atom no alias spells, as Erlang's are, has none to give.
    fn inferred_alias(&self, module: ModuleId, span: Span) -> Result<String, FatalError> {
        let name = self
            .world
            .module_name(module)
            .expect("an aliased module is a named module");
        alias_spelling(&name.atom_name())
            .and_then(|_| name.segments().last().cloned())
            .ok_or_else(|| {
                emit_job_diagnostic(
                    self.telemetry,
                    Diagnostic::error(
                        codes::RESOLVE_ALIAS_NAME,
                        format!(
                            "alias cannot be inferred automatically for module: {name}, please use the :as option. Implicit aliasing is only supported with Elixir modules"
                        ),
                        span,
                    ),
                )
            })
    }

    /// Binds `name` for the code below, and, when `expansion` wrote the alias,
    /// for the names that expansion wrote.
    fn bind_alias(&mut self, name: &str, module: ModuleId, expansion: Option<&VarCounter>) {
        self.bind_module_name(name, module);
        if let Some(expansion) = expansion {
            self.namespace = self
                .world
                .bind_quoted_alias(self.namespace, name, expansion.clone(), module);
        }
    }

    /// `Elixir` is the root every module hangs from, so no scope gives that
    /// name to a module.
    fn refuse_renaming_the_root(&self, name: &str, span: Span) -> Result<(), FatalError> {
        if name != ALIAS_ATOM_ROOT {
            return Ok(());
        }
        Err(emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::RESOLVE_ALIAS_NAME,
                format!("`{name}` is the root of every module, so it cannot be the name of an alias"),
                span,
            ),
        ))
    }

    fn bind_module_name(&mut self, name: &str, module: ModuleId) {
        self.namespace = self
            .world
            .bind_namespace(self.namespace, name.to_string(), NamespaceSymbol::Module(module));
    }

    fn apply_require(&mut self, import: &ImportForm) -> Result<Option<JobEffects>, FatalError> {
        let required_module = self.start(import)?;
        self.bind_required_names(import, required_module)?;
        self.namespace = self.world.bind_required_module(self.namespace, required_module);
        if self.world.module_interface_revision(required_module).is_none() {
            return Ok(Some(self.wait_for_module_interface(required_module)));
        }
        self.reads.push(FactKey::ModuleInterface(required_module));
        let callables = self.world.module_interface(required_module).callables().to_vec();
        let macros = self.selected_macros(import, &callables)?;
        for function in macros {
            self.namespace = self.world.bind_required_macro(self.namespace, function);
        }
        Ok(None)
    }

    /// The macros a `require` makes callable by their qualified names: every
    /// macro the module exports, or the ones `only:` names or `except:` does
    /// not deny. A name that is not an exported macro is refused.
    fn selected_macros(
        &self,
        import: &ImportForm,
        callables: &[ModuleInterfaceCallable],
    ) -> Result<Vec<FunctionId>, FatalError> {
        let macros = || {
            callables
                .iter()
                .filter(|callable| callable.kind == InterfaceCallableKind::Macro)
        };
        let exported_macro = |name: &str, arity: usize| {
            macros()
                .find(|callable| callable.matches_name_arity(name, arity))
                .ok_or_else(|| self.not_an_exported_macro(import, name, arity))
        };
        match (&import.only, &import.except) {
            (Some(ImportSelection::Listed(only)), _) => only
                .iter()
                .map(|(name, arity)| exported_macro(name, *arity).map(|callable| callable.function))
                .collect(),
            (Some(ImportSelection::Kind(kind)), _) => Ok(macros()
                .filter(|callable| is_of_kind(callable, *kind))
                .map(|callable| callable.function)
                .collect()),
            (None, Some(except)) => {
                for (name, arity) in except {
                    exported_macro(name, *arity)?;
                }
                Ok(macros()
                    .filter(|callable| {
                        !except
                            .iter()
                            .any(|denied| callable.matches_name_arity(&denied.0, denied.1))
                    })
                    .map(|callable| callable.function)
                    .collect())
            }
            (None, None) => Ok(macros().map(|callable| callable.function).collect()),
        }
    }

    fn not_an_exported_macro(&self, import: &ImportForm, name: &str, arity: usize) -> FatalError {
        emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::RESOLVE_UNKNOWN_IMPORT,
                format!("module `{}` does not export macro `{}/{}`", import.module, name, arity),
                import.span,
            ),
        )
    }

    /// The first step of `import` and `require`: the module the path names,
    /// which must be one this scope can load.
    fn start(&mut self, import: &ImportForm) -> Result<ModuleId, FatalError> {
        let module = self.world.resolve_module_target(self.namespace, &import.module);
        self.refuse_module_not_loaded_here(import, module)?;
        let requester = self.interface_requester(import.span);
        self.world.note_module_reference_expectation(module, requester);
        Ok(module)
    }

    /// Makes the written path reach `module` through its first segment. An atom
    /// or a path written from `Elixir` reaches it from any scope already.
    fn bind_required_module_path(&mut self, import: &ImportForm, module: ModuleId) {
        let ModuleTarget::Unresolved(path) = &import.module else {
            return;
        };
        if path.written_from_root().is_some() {
            return;
        }
        let Some((first, rest)) = path.segments().split_first() else {
            return;
        };
        let bound_module = if rest.is_empty() {
            module
        } else {
            match self.world.lookup_namespace(self.namespace, first) {
                Some(NamespaceSymbol::Module(prefix)) => prefix,
                _ => self
                    .world
                    .reference_module(ModuleName::from_segments(vec![first.clone()])),
            }
        };
        self.bind_module_name(first, bound_module);
    }

    /// `import M` brings in what `M` exports, `only:` and `except:` choosing,
    /// and replaces what an earlier import of `M` brought in. `except:` alone,
    /// where the scope already imports `M`, instead takes its names away from
    /// what is imported. It waits for the interface whatever it selects, so the
    /// names it binds are the same however often the scope is walked.
    fn apply_import(&mut self, import: &ImportForm) -> Result<Option<JobEffects>, FatalError> {
        let module = self.start(import)?;
        if let (None, Some(except)) = (&import.only, &import.except)
            && self.world.imports(self.namespace, module)
        {
            self.except_from_standing_import(module, except);
            return Ok(None);
        }
        self.namespace = self.world.replace_imports_of(self.namespace, module);
        if let Some(ImportSelection::Listed(only)) = &import.only
            && self.world.is_prelude(self.source_owner)
        {
            self.bind_expected_imports(import, module, only);
            return Ok(None);
        }
        if self.world.module_interface_revision(module).is_none() {
            return Ok(Some(self.wait_for_module_interface(module)));
        }
        self.reads.push(FactKey::ModuleInterface(module));
        self.bind_interface_imports(import, module)?;
        Ok(None)
    }

    /// Binds the prelude's import of `Kernel`. Every module is defined on top of
    /// the prelude, `Kernel` too, so the prelude cannot wait for it: each name
    /// is a reference `Kernel`'s interface is expected to answer.
    fn bind_expected_imports(&mut self, import: &ImportForm, module: ModuleId, only: &[(String, usize)]) {
        for (name, arity) in only {
            let function = self.world.reference_module_interface_callable(
                module,
                name.clone(),
                *arity,
                InterfaceCallableKind::Callable,
                Some(self.interface_requester(import.span)),
            );
            let callable = ModuleInterfaceCallable {
                function,
                reference: self.world.function_ref(function).clone(),
                kind: InterfaceCallableKind::Callable,
                variadic: false,
            };
            self.bind_imported(module, &callable);
        }
    }

    /// Leaves the names of `except` out of the import of `module` the scope
    /// holds. Nothing is bound again, so what the earlier import did not bring
    /// in stays out, and a name the module does not export leaves nothing out.
    fn except_from_standing_import(&mut self, module: ModuleId, except: &[(String, usize)]) {
        for (name, arity) in except {
            self.namespace = self.world.bind_import_exception(self.namespace, module, name, *arity);
        }
    }

    fn bind_imported(&mut self, module: ModuleId, callable: &ModuleInterfaceCallable) {
        self.namespace = self.world.bind_import(
            self.namespace,
            module,
            callable.reference.name(),
            callable.reference.arity,
            callable.namespace_symbol(),
        );
    }

    /// Binds the callables an `import` selects from `module`'s published
    /// interface: the `only` list in its order, a kind of callable, or every
    /// callable `except` does not deny.
    fn bind_interface_imports(&mut self, import: &ImportForm, module: ModuleId) -> Result<(), FatalError> {
        let callables = self.world.module_interface(module).callables().to_vec();
        match (&import.only, &import.except) {
            (Some(ImportSelection::Listed(only)), _) => {
                for (name, arity) in only {
                    let callable = self.exported(import, &callables, name, *arity)?;
                    self.bind_imported(module, callable);
                }
            }
            (Some(ImportSelection::Kind(kind)), _) => {
                for callable in callables.iter().filter(|callable| is_of_kind(callable, *kind)) {
                    self.bind_imported(module, callable);
                }
            }
            (None, Some(except)) => {
                for (name, arity) in except {
                    self.namespace = self.world.bind_import_exception(self.namespace, module, name, *arity);
                }
                for callable in callables.iter().filter(|callable| {
                    !except
                        .iter()
                        .any(|denied| callable.matches_name_arity(&denied.0, denied.1))
                }) {
                    self.bind_imported(module, callable);
                }
            }
            (None, None) => {
                for callable in &callables {
                    self.bind_imported(module, callable);
                }
            }
        }
        Ok(())
    }

    /// The callable of `callables` that a name and arity in an `only:` list
    /// stands for, or the refusal that it exports none.
    fn exported<'c>(
        &self,
        import: &ImportForm,
        callables: &'c [ModuleInterfaceCallable],
        name: &str,
        arity: usize,
    ) -> Result<&'c ModuleInterfaceCallable, FatalError> {
        callables
            .iter()
            .find(|callable| callable.matches_name_arity(name, arity))
            .ok_or_else(|| {
                emit_job_diagnostic(
                    self.telemetry,
                    Diagnostic::error(
                        codes::RESOLVE_UNKNOWN_IMPORT,
                        format!("module `{}` does not export `{}/{}`", import.module, name, arity),
                        import.span,
                    ),
                )
            })
    }

    /// A module is not loaded until its definition has ended, so neither the
    /// module nor one defined inside it can require or import it, and the
    /// scope that defines it cannot until then.
    fn refuse_module_not_loaded_here(&self, import: &ImportForm, module: ModuleId) -> Result<(), FatalError> {
        let name = self.world.diagnosed_module_name(module);
        let refusal = if module == self.current_module {
            format!("you are trying to use/import/require the module {name} which is currently being defined.")
        } else if self.encloses_this_module(module) || self.defines_but_has_not_loaded(module, import.span) {
            format!(
                "module {name} is not loaded but was defined. This happens when you depend on a module in the same context in which it is defined. Try defining the module outside the context that uses it."
            )
        } else {
            return Ok(());
        };
        Err(emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(codes::RESOLVE_MODULE_NOT_LOADED, refusal, import.span),
        ))
    }

    fn encloses_this_module(&self, module: ModuleId) -> bool {
        self.world
            .module_defined_within(self.current_module, module, self.source_owner)
    }

    fn defines_but_has_not_loaded(&self, module: ModuleId, position: Span) -> bool {
        let loaded = match self.place {
            DirectivePlace::ModuleBody => false,
            DirectivePlace::FunctionBody => !self.world.module_is_written_after(module, position),
        };
        !loaded
            && self
                .world
                .module_defined_within(module, self.current_module, self.source_owner)
    }

    fn interface_requester(&self, span: Span) -> InterfaceRequester {
        InterfaceRequester {
            owner: self.source_owner,
            module: self.current_module,
            span,
        }
    }

    fn wait_for_module_interface(&self, module: ModuleId) -> JobEffects {
        // `FactKey::ModuleInterface`'s producer is demand-selected in
        // `World::demand_fact_producer` (Job::DefineModule when the module has
        // source state or is a runtime module, else Job::DefineModuleInterface).
        JobEffects::wait_on_current(FactKey::ModuleInterface(module))
    }
}

fn is_of_kind(callable: &ModuleInterfaceCallable, kind: CallableKind) -> bool {
    match kind {
        CallableKind::Macros => callable.kind == InterfaceCallableKind::Macro,
        CallableKind::Functions => callable.kind != InterfaceCallableKind::Macro,
        CallableKind::Sigils => callable.reference.name().starts_with("sigil_"),
    }
}

/// The module a directive names: the one a body's statement is the value of. A
/// group names the last of its members.
pub(crate) fn directive_module(world: &mut World, namespace: Namespace, directive: &Directive) -> ModuleId {
    match directive {
        Directive::Alias(alias) => {
            let binding = alias.bindings.last().expect("an alias binds at least one name");
            world.resolve_module_target(namespace, &binding.module)
        }
        Directive::Import(forms) | Directive::Require(forms) => {
            let form = forms.last().expect("a directive names at least one module");
            world.resolve_module_target(namespace, &form.module)
        }
    }
}

/// What a body's scope becomes after `directive`.
pub(crate) fn advance_scope<T: crate::telemetry::Telemetry>(
    mut application: ScopeDirective<'_, T>,
    scope: ScopeSnapshot,
    directive: &Directive,
) -> Result<DirectedScope, FatalError> {
    application.namespace = scope.namespace();
    Ok(match application.apply(directive)? {
        Some(effects) => DirectedScope::Blocked(Box::new(effects)),
        None => DirectedScope::Moved(scope.with_namespace(application.namespace)),
    })
}
