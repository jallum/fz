//! Compiler2's in-house type-name resolver.
//!
//! Resolution is the second half of the in-house naming subsystem: the
//! [`super::type_expr`] parser turns syntax into a resolution-free [`TypeExpr`],
//! and this module turns that tree into a hard compiler2 [`Ty`] by classifying
//! each name *against the namespace captured where the declaration appeared* —
//! a builtin scalar, a declared type (read from the `TypeDefined` store), or a
//! free type variable. No `ModuleTypeEnv`, no re-lexing, no whole-program
//! assumption.
//!
//! The single interner rule is absolute: every type is minted through
//! [`World::types_mut`], the one compiler2 [`Types`](super::types::Types). There
//! is no throwaway interner and no legacy re-projection on this path.
//!
//! Two products: [`World::resolve_type_def`] resolves a `@type` body to a
//! [`TypeDef`] (for `DeriveTypeDef` to publish), and [`World::resolve_spec`]
//! resolves an `@spec` to a [`ResolvedSpec`] — hard types plus their structural
//! shapes — for the contract and dispatch seams to consume.

use crate::fast_hash::HashMap;

use crate::ast::{SpecDecl, TypeExprBody};
use crate::diag::Diagnostic;
use crate::diag::codes;
use crate::modules::identity::ModuleName;
use crate::source::Span;
use crate::type_expr::ResolvedSpecDecl;

use super::identity::{NotedTypeDecl, TypeName};
use super::namespace::Namespace;
use super::type_expr::{MapTypePair, NominalKind, TypeExpr, TypeExprError, parse_type_expr};
use super::typedef::TypeDef;
use super::types::{MapKey, MapTypeEntry, MapTypeKey, Ty, TypeVarId, Types};
use super::world::World;

/// An `@spec` resolved against its captured namespace: hard compiler2 types in
/// argument/result position plus the `when`-clause bounds.
#[derive(Debug, Clone)]
pub(crate) struct ResolvedSpec {
    pub(crate) params: Vec<Ty>,
    pub(crate) result: Ty,
    pub(crate) constraints: HashMap<TypeVarId, Ty>,
}

/// How a name in type position classifies once measured against the namespace.
enum NameClass {
    /// A builtin constructor found in the [`CONSTRUCTORS`] registry — minted
    /// directly, never namespace-resolved.
    Builtin(&'static ConstructorEntry),
    /// A declared type, read from the `TypeDefined` store at this identity.
    Named(TypeName),
    /// A free type variable, bound to this id for the rest of the declaration.
    Var(TypeVarId),
    /// A name that is neither builtin, declared, nor a single-letter variable.
    Unknown,
}

/// How many type arguments a registered constructor accepts.
enum Arity {
    /// Exactly `n` arguments.
    Fixed(usize),
    /// Between `min` and `max` arguments, inclusive.
    Range(usize, usize),
    /// Either of two counts and nothing between them.
    Either(usize, usize),
}

impl Arity {
    fn accepts(&self, n: usize) -> bool {
        match self {
            Arity::Fixed(k) => n == *k,
            Arity::Range(min, max) => (*min..=*max).contains(&n),
            Arity::Either(a, b) => n == *a || n == *b,
        }
    }
}

impl std::fmt::Display for Arity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Arity::Fixed(k) => write!(f, "{k}"),
            Arity::Range(min, max) => write!(f, "{min} to {max}"),
            Arity::Either(a, b) => write!(f, "{a} or {b}"),
        }
    }
}

/// One entry in the builtin type-constructor registry: a name in type
/// position, the number of type arguments it accepts, and how to mint the
/// `Ty` once those arguments are resolved and arity-checked.
struct ConstructorEntry {
    name: &'static str,
    arity: Arity,
    build: fn(&mut Types, &[Ty]) -> Ty,
}

/// The single authoritative source for every builtin type-constructor name:
/// the nullary scalars (including `map`, `tuple` and `fun`, the
/// fully-unconstrained "any map", "any tuple" and "any function" types — the
/// named counterparts to the structural `%{k => v}`, `{T, U}` and `(T) -> U`
/// syntax — and `function`, which is `fun`, as in Elixir) plus the
/// two parametric constructors, `list` (0 or 1 type argument —
/// `list()`/`list(any)` and `[T]` mint the identical `Ty`) and `resource`
/// (0 or 1 type argument, defaulting the payload to `any`).
///
/// `maybe_improper_list` and `nonempty_maybe_improper_list` are Elixir's lists
/// with a terminator (no arguments, or the element and terminator types), and
/// `nonempty_improper_list` takes the element and terminator types alone; see
/// `terminated_list`.
///
/// `byte`, `iolist` and `iodata` are Elixir's: `iodata` is `binary | iolist`,
/// and `iolist` is recursive (see `iolist`). `byte`, `neg_integer`,
/// `non_neg_integer` and `pos_integer` are `integer`, because the lattice has
/// no integer ranges.
///
/// `none` is the bottom type, the type no value has, and `no_return` is its
/// name for a function's result. Names Elixir defines in terms of these
/// (`number`, `timeout`, `struct`, ...) are `@type`s in the prelude,
/// `lib/runtime.fz`.
///
/// `dynamic` is `any`: a typespec's `dynamic()` is the statically unknown
/// type, which a spec check treats the same as `term()`, as Erlang's typespec
/// reference says Dialyzer does.
///
/// `tuple` takes no arguments: `{T, U}` is the only fixed-arity spelling.
#[rustfmt::skip]
const CONSTRUCTORS: &[ConstructorEntry] = &[
    ConstructorEntry { name: "nil",      arity: Arity::Fixed(0), build: |t, _| t.nil() },
    ConstructorEntry { name: "boolean",  arity: Arity::Fixed(0), build: |t, _| t.bool() },
    ConstructorEntry { name: "integer",  arity: Arity::Fixed(0), build: |t, _| t.int() },
    ConstructorEntry { name: "float",    arity: Arity::Fixed(0), build: |t, _| t.float() },
    ConstructorEntry { name: "c_pointer", arity: Arity::Fixed(0), build: |t, _| t.c_pointer() },
    ConstructorEntry { name: "binary",   arity: Arity::Fixed(0), build: |t, _| t.str_t() },
    ConstructorEntry { name: "bitstring", arity: Arity::Fixed(0), build: |t, _| t.bitstring() },
    ConstructorEntry { name: "atom",     arity: Arity::Fixed(0), build: |t, _| t.atom() },
    ConstructorEntry { name: "any",      arity: Arity::Fixed(0), build: |t, _| t.any() },
    ConstructorEntry { name: "term",     arity: Arity::Fixed(0), build: |t, _| t.any() },
    ConstructorEntry { name: "dynamic",  arity: Arity::Fixed(0), build: |t, _| t.any() },
    ConstructorEntry { name: "none",     arity: Arity::Fixed(0), build: |t, _| t.none() },
    ConstructorEntry { name: "no_return", arity: Arity::Fixed(0), build: |t, _| t.none() },
    ConstructorEntry { name: "utf8",     arity: Arity::Fixed(0), build: |t, _| { let inner = t.str_t(); t.mint_brand(inner, "utf8") } },
    ConstructorEntry { name: "byte",     arity: Arity::Fixed(0), build: |t, _| t.int() },
    ConstructorEntry { name: "neg_integer", arity: Arity::Fixed(0), build: |t, _| t.int() },
    ConstructorEntry { name: "non_neg_integer", arity: Arity::Fixed(0), build: |t, _| t.int() },
    ConstructorEntry { name: "pos_integer", arity: Arity::Fixed(0), build: |t, _| t.int() },
    ConstructorEntry { name: "iolist",   arity: Arity::Fixed(0), build: |t, _| iolist(t) },
    ConstructorEntry { name: "iodata",   arity: Arity::Fixed(0), build: |t, _| { let binary = t.str_t(); let iolist = iolist(t); t.union(binary, iolist) } },
    ConstructorEntry { name: "pid",      arity: Arity::Fixed(0), build: |t, _| t.pid() },
    ConstructorEntry { name: "ref",      arity: Arity::Fixed(0), build: |t, _| t.reference() },
    ConstructorEntry { name: "list",     arity: Arity::Range(0, 1), build: |t, a| { let inner = a.first().copied().unwrap_or_else(|| t.any()); t.list(inner) } },
    ConstructorEntry { name: "nonempty_list", arity: Arity::Range(0, 1), build: |t, a| { let inner = a.first().copied().unwrap_or_else(|| t.any()); t.non_empty_list(inner) } },
    ConstructorEntry { name: "maybe_improper_list", arity: Arity::Either(0, 2), build: |t, a| terminated_list(t, a, Terminated::PossiblyEmpty) },
    ConstructorEntry { name: "nonempty_improper_list", arity: Arity::Fixed(2), build: |t, a| terminated_list(t, a, Terminated::NeverProper) },
    ConstructorEntry { name: "nonempty_maybe_improper_list", arity: Arity::Either(0, 2), build: |t, a| terminated_list(t, a, Terminated::NonEmpty) },
    ConstructorEntry { name: "resource", arity: Arity::Range(0, 1), build: |t, a| { let inner = a.first().copied().unwrap_or_else(|| t.any()); t.resource(inner) } },
    ConstructorEntry { name: "map",      arity: Arity::Fixed(0), build: |t, _| t.map_top() },
    ConstructorEntry { name: "tuple",    arity: Arity::Fixed(0), build: |t, _| t.tuple_top() },
    ConstructorEntry { name: "fun",      arity: Arity::Fixed(0), build: |t, _| t.fun_top() },
    ConstructorEntry { name: "function", arity: Arity::Fixed(0), build: |t, _| t.fun_top() },
];

/// Which of Elixir's three lists with a terminator a name spells.
enum Terminated {
    /// `[]`, or a non-empty list ending in `[]` or the terminator.
    PossiblyEmpty,
    /// A non-empty list ending in the terminator, never in `[]`.
    NeverProper,
    /// A non-empty list ending in `[]` or the terminator.
    NonEmpty,
}

/// `name(element, terminator)`, or the bare `name()` for the shapes Elixir
/// defines it for, both `any`.
fn terminated_list(types: &mut Types, args: &[Ty], shape: Terminated) -> Ty {
    let (elem, last) = match args {
        [elem, last] => (*elem, *last),
        _ => (types.any(), types.any()),
    };
    let empty = types.empty_list();
    match shape {
        Terminated::PossiblyEmpty => {
            let last = types.union(last, empty);
            types.possibly_empty_cons(elem, last)
        }
        Terminated::NeverProper => {
            let last = types.difference(last, empty);
            types.cons(elem, last)
        }
        Terminated::NonEmpty => {
            let last = types.union(last, empty);
            types.cons(elem, last)
        }
    }
}

/// Elixir's `iolist()`:
/// `maybe_improper_list(byte | binary | iolist, binary | [])`, so a binary may
/// end the list as well as `[]`. `byte()` is `integer`, since the lattice has
/// no integer ranges.
fn iolist(types: &mut Types) -> Ty {
    types.recursive(1, |types, binders| {
        let int = types.int();
        let binary = types.str_t();
        let leaf = types.union(int, binary);
        let element = types.union(leaf, binders[0]);
        let empty = types.empty_list();
        let last = types.union(binary, empty);
        vec![types.possibly_empty_cons(element, last)]
    })[0]
}

fn find_constructor(name: &str) -> Option<&'static ConstructorEntry> {
    CONSTRUCTORS.iter().find(|entry| entry.name == name)
}

/// What a name means while one type expression resolves: the type variables
/// written so far, and, inside a cycle of `@type`s that name each other, the
/// binder each member's name stands for.
struct TypeScope<'c> {
    vars: HashMap<String, TypeVarId>,
    cycle: &'c [(TypeName, Ty)],
}

impl<'c> TypeScope<'c> {
    fn open() -> Self {
        Self::within(&[])
    }

    fn within(cycle: &'c [(TypeName, Ty)]) -> Self {
        Self {
            vars: HashMap::default(),
            cycle,
        }
    }

    fn binder_of(&self, name: &TypeName) -> Option<Ty> {
        self.cycle
            .iter()
            .find(|(member, _)| member == name)
            .map(|(_, binder)| *binder)
    }
}

/// One type variable as a spec writes it: how often, and where first.
struct VariableUse {
    name: String,
    count: usize,
    first: Span,
}

/// Every type variable in `written`, in the order the spec first writes it.
fn variable_uses(vars: &HashMap<String, TypeVarId>, written: &[TypeExpr]) -> Vec<VariableUse> {
    let mut uses: Vec<VariableUse> = Vec::new();
    for expr in written {
        expr.visit_bare_names(&mut |name, span| {
            if !vars.contains_key(name) {
                return;
            }
            match uses.iter_mut().find(|known| known.name == name) {
                Some(known) => known.count += 1,
                None => uses.push(VariableUse {
                    name: name.to_string(),
                    count: 1,
                    first: span,
                }),
            }
        });
    }
    uses
}

/// Elixir's rule for a spec's type variables: `when` declares each one, and
/// one declared `var` links at least two positions, because a variable that
/// links nothing is just `term()`.
fn check_declared_variables(
    spec: &SpecDecl,
    vars: &HashMap<String, TypeVarId>,
    written: &[TypeExpr],
) -> Result<(), TypeExprError> {
    for VariableUse { name, count, first } in variable_uses(vars, written) {
        match spec.constraints.iter().find(|(declared, _)| *declared == name) {
            None => {
                return Err(TypeExprError {
                    msg: format!(
                        "type variable `{name}` is not declared; declare it in `when`, as `{name}: var` when it links two positions or `{name}: term()` when it does not"
                    ),
                    span: first,
                });
            }
            Some((_, bound)) if bound.declares_no_bound() && count == 1 => {
                return Err(TypeExprError {
                    msg: format!(
                        "type variable `{name}` is used only once; a `var` links two positions, so a variable used once is written `{name}: term()`"
                    ),
                    span: first,
                });
            }
            Some(_) => {}
        }
    }
    Ok(())
}

impl World {
    /// Resolves a noted `@type` declaration to its [`TypeDef`]. Formal
    /// parameters take variable ids `0..params.len()` in declaration order, so a
    /// parametric body resolves to a template a use site instantiates by
    /// substitution. A `refines` or `opaque` nominal brands the inner type
    /// under the type's qualified tag — an opaque type's values are its inner
    /// type's values, exactly like a refinement; only a `ProtocolDomain`
    /// marker publishes a pure nominal tag with no inner.
    pub(crate) fn resolve_type_def(&mut self, name: &TypeName, decl: &NotedTypeDecl) -> Result<TypeDef, TypeExprError> {
        self.resolve_type_def_within(name, decl, &[])
    }

    /// Resolves the `@type`s of one cycle of declarations that name each
    /// other, in `members`' order. Each member's name stands for its own
    /// binder while the bodies resolve, and the bodies are solved together as
    /// one recursive type. A member that solves to no values names itself on
    /// every path through it, and is refused at its declaration.
    pub(crate) fn resolve_type_cycle(
        &mut self,
        members: &[(TypeName, NotedTypeDecl)],
    ) -> Result<Vec<TypeDef>, TypeExprError> {
        let equations = self.types_mut().recursive_equations(members.len());
        let cycle: Vec<(TypeName, Ty)> = members
            .iter()
            .map(|(name, _)| name.clone())
            .zip(equations.binders().iter().copied())
            .collect();
        let mut definitions = Vec::with_capacity(members.len());
        for (name, decl) in members {
            definitions.push(self.resolve_type_def_within(name, decl, &cycle)?);
        }
        let bodies: Vec<Ty> = definitions.iter().map(|definition| definition.ty).collect();
        let solved = self.types_mut().solve_recursive(equations, &bodies);
        for ((name, decl), ty) in members.iter().zip(&solved) {
            if self.types().is_empty(ty) {
                return Err(TypeExprError {
                    msg: format!(
                        "type `{}` has no values: every way through it names `{}` again",
                        name.name, name.name
                    ),
                    span: decl.span,
                });
            }
        }
        Ok(definitions
            .into_iter()
            .zip(solved)
            .map(|(definition, ty)| TypeDef { ty, ..definition })
            .collect())
    }

    fn resolve_type_def_within(
        &mut self,
        name: &TypeName,
        decl: &NotedTypeDecl,
        cycle: &[(TypeName, Ty)],
    ) -> Result<TypeDef, TypeExprError> {
        let mut scope = TypeScope::within(cycle);
        let params: Vec<TypeVarId> = decl
            .params
            .iter()
            .enumerate()
            .map(|(index, param)| {
                let id = TypeVarId(index as u32);
                scope.vars.insert(param.clone(), id);
                id
            })
            .collect();
        let inner = self.resolve_ty(decl.namespace, &decl.body.inner, &mut scope)?;
        let ty = match decl.body.kind {
            NominalKind::Plain => inner,
            NominalKind::Refines | NominalKind::Opaque => {
                let tag = self.qualified_type_tag(name);
                self.types_mut().mint_brand(inner, &tag)
            }
            NominalKind::ProtocolDomain => {
                let protocol = self
                    .module_name(name.module)
                    .cloned()
                    .expect("a protocol-domain marker is declared inside its own named protocol module");
                self.types_mut().protocol_domain_of(protocol)
            }
        };
        Ok(TypeDef { ty, params })
    }

    /// Resolves an `@spec` to hard types against the namespace captured where
    /// the spec appears. Free type variables are allocated first-seen and
    /// shared across every position and the `when`-clause bounds.
    pub(crate) fn resolve_spec(
        &mut self,
        namespace: Namespace,
        spec: &SpecDecl,
    ) -> Result<ResolvedSpec, TypeExprError> {
        let mut scope = TypeScope::open();
        let mut written = Vec::with_capacity(spec.param_body_tokens.len() + 1 + spec.constraints.len());
        let mut params = Vec::with_capacity(spec.param_body_tokens.len());
        for body in &spec.param_body_tokens {
            let expr = parse_type_expr(&body.0)?;
            params.push(self.resolve_ty(namespace, &expr, &mut scope)?);
            written.push(expr);
        }
        let result_expr = parse_type_expr(&spec.result_body_tokens.0)?;
        let result = self.resolve_ty(namespace, &result_expr, &mut scope)?;
        written.push(result_expr);
        let mut constraints = HashMap::default();
        for (var_name, body) in &spec.constraints {
            let Some(&id) = scope.vars.get(var_name) else {
                return Err(TypeExprError {
                    msg: format!("constraint references unknown type variable `{}`", var_name),
                    span: body.0.first().map(|token| token.span).unwrap_or(Span::DUMMY),
                });
            };
            if body.declares_no_bound() {
                continue;
            }
            let expr = parse_type_expr(&body.0)?;
            let bound = self.resolve_ty(namespace, &expr, &mut scope)?;
            constraints.insert(id, bound);
            written.push(expr);
        }
        check_declared_variables(spec, &scope.vars, &written)?;
        // fz-hwn.27.14 — address the whole spec scope at the binder. The
        // resolver's first-occurrence ids are raw material; a variable's
        // canonical identity is its STRUCTURAL ADDRESS (param i -> a{i}, result
        // -> r0, nested by path), assigned here in one whole-scope pass so two
        // alpha-equivalent specs intern byte-identical. Names and bounds re-key
        // through the env, never escaping un-addressed (addressing > encounter).
        let (arrow, env) = self.types_mut().address_arrow_with_env(&params, result);
        let params = self.types_mut().arrow_params(&arrow).to_vec();
        let result = self
            .types_mut()
            .arrow_result(&arrow)
            .expect("an addressed spec arrow has a result slot");
        let mut sigma: HashMap<TypeVarId, Ty> = HashMap::with_capacity_and_hasher(env.len(), Default::default());
        for (&original, &address) in &env {
            let addressed_var = self.types_mut().type_var(address);
            sigma.insert(original, addressed_var);
        }
        let mut addressed_constraints = HashMap::with_capacity_and_hasher(constraints.len(), Default::default());
        for (var, bound) in constraints {
            let address = env.get(&var).copied().unwrap_or(var);
            let bound = self.types_mut().instantiate(&bound, &sigma);
            addressed_constraints.insert(address, bound);
        }
        Ok(ResolvedSpec {
            params,
            result,
            constraints: addressed_constraints,
        })
    }

    /// Resolves a source `TypeExprBody` directly against a captured namespace.
    /// Consumers that own one type-position (parameter annotations, extern wire
    /// hints after semantic resolution) use this instead of rebuilding a
    /// module-wide environment.
    pub(crate) fn resolve_type_expr_body(
        &mut self,
        namespace: Namespace,
        body: &TypeExprBody,
    ) -> Result<Ty, TypeExprError> {
        let expr = parse_type_expr(&body.0)?;
        self.resolve_ty(namespace, &expr, &mut TypeScope::open())
    }

    /// A parsed type expression against the namespace that wrote it.
    pub(crate) fn resolve_type_expr(&mut self, namespace: Namespace, expr: &TypeExpr) -> Result<Ty, TypeExprError> {
        self.resolve_ty(namespace, expr, &mut TypeScope::open())
    }

    /// Resolves one spec to the shared downstream contract shape:
    /// params/result/constraints over hard compiler2 `Ty`.
    pub(crate) fn resolve_spec_decl(
        &mut self,
        namespace: Namespace,
        spec: &SpecDecl,
    ) -> Result<ResolvedSpecDecl<Ty>, TypeExprError> {
        let resolved = self.resolve_spec(namespace, spec)?;
        Ok(ResolvedSpecDecl {
            params: resolved.params,
            result: resolved.result,
            constraints: resolved.constraints,
        })
    }

    fn resolve_ty(
        &mut self,
        namespace: Namespace,
        expr: &TypeExpr,
        scope: &mut TypeScope<'_>,
    ) -> Result<Ty, TypeExprError> {
        match expr {
            TypeExpr::Name { path, args, span } => self.resolve_name(namespace, path, args, *span, scope),
            TypeExpr::List(inner) => {
                let elem = self.resolve_ty(namespace, inner, scope)?;
                Ok(self.types_mut().list(elem))
            }
            // `[]` in type position is the empty-list type (list axis, kind
            // LIST) — Elixir typespec parity, and distinct from the atom
            // `nil` written in expr/type position (`nil()`, atom axis).
            TypeExpr::EmptyList => Ok(self.types_mut().empty_list()),
            TypeExpr::Tuple(elems) => {
                let tys = self.resolve_each(namespace, elems, scope)?;
                Ok(self.types_mut().tuple(&tys))
            }
            TypeExpr::Arrow { params, result } => {
                let param_tys = self.resolve_each(namespace, params, scope)?;
                let result_ty = self.resolve_ty(namespace, result, scope)?;
                Ok(self.types_mut().arrow(&param_tys, result_ty))
            }
            TypeExpr::Union(elems) => {
                let tys = self.resolve_each(namespace, elems, scope)?;
                let mut tys = tys.into_iter();
                let mut acc = tys.next().expect("a parsed union has at least two members");
                for ty in tys {
                    acc = self.types_mut().union(acc, ty);
                }
                Ok(acc)
            }
            TypeExpr::StructRecord { module, fields, .. } => {
                let module_name = ModuleName::from_segments(module.clone());
                let module_id = self.resolve_module_name(namespace, &module_name);
                // The durable `defstruct` store. Every consumer that reaches
                // this arm — `@type` (`note_pending_types`), `@spec`, and
                // param annotations (`record_function_type_refs`) — records
                // its `%Mod{...}` field obligations and its `StructDefined`
                // wait at publish time, so by the time this runs the wait is
                // satisfied and the schema is present; a field the schema
                // does not declare is diagnosed through that obligation,
                // never dropped here. This read only asks for what the
                // schema says exists.
                let mut written = Vec::with_capacity(fields.len());
                for (name, field) in fields {
                    written.push((name.clone(), self.resolve_ty(namespace, field, scope)?));
                }
                Ok(self.struct_record_ty(module_id, written))
            }
            TypeExpr::Map(pairs) => {
                let mut entries = Vec::with_capacity(pairs.len());
                for pair in pairs {
                    let keys = self.resolve_map_keys(namespace, pair, scope)?;
                    let value = self.resolve_ty(namespace, &pair.value, scope)?;
                    entries.extend(
                        keys.into_iter()
                            .map(|(key, optional)| MapTypeEntry { key, optional, value }),
                    );
                }
                Ok(self.types_mut().map_of_entries(&entries))
            }
            TypeExpr::AtomLit(name) => Ok(self.types_mut().atom_lit(name)),
            // The lattice cannot express a numeric singleton (Elixir's
            // descr draws the same line): a literal in type position means
            // its kind, and says so once.
            TypeExpr::IntLit(value) => {
                self.warn_numeric_literal_type(&value.to_string());
                Ok(self.types_mut().int())
            }
            TypeExpr::FloatLit(bits) => {
                self.warn_numeric_literal_type(&f64::from_bits(*bits).to_string());
                Ok(self.types_mut().float())
            }
            TypeExpr::Wildcard => Ok(self.types_mut().any()),
        }
    }

    fn resolve_each(
        &mut self,
        namespace: Namespace,
        exprs: &[TypeExpr],
        scope: &mut TypeScope<'_>,
    ) -> Result<Vec<Ty>, TypeExprError> {
        let mut tys = Vec::with_capacity(exprs.len());
        for expr in exprs {
            tys.push(self.resolve_ty(namespace, expr, scope)?);
        }
        Ok(tys)
    }

    fn resolve_name(
        &mut self,
        namespace: Namespace,
        path: &[String],
        args: &[TypeExpr],
        span: Span,
        scope: &mut TypeScope<'_>,
    ) -> Result<Ty, TypeExprError> {
        let name_error = |msg: &str| TypeExprError {
            msg: format!("{} `{}`", msg, path.join(".")),
            span,
        };
        let arg_tys = self.resolve_each(namespace, args, scope)?;
        match self.classify_name(namespace, path, args.len(), scope) {
            NameClass::Builtin(entry) => {
                if !entry.arity.accepts(args.len()) {
                    return Err(name_error(&format!(
                        "expected {} type argument(s), got {}",
                        entry.arity,
                        args.len()
                    )));
                }
                Ok((entry.build)(self.types_mut(), &arg_tys))
            }
            NameClass::Named(type_name) => {
                if let Some(binder) = scope.binder_of(&type_name) {
                    if !self.passes_own_parameters(&arg_tys) {
                        return Err(TypeExprError {
                            msg: format!(
                                "a recursive type must pass its own parameters, in order, where it names itself; `{}` does not",
                                path.join(".")
                            ),
                            span,
                        });
                    }
                    return Ok(binder);
                }
                let Some(ty) = self.instantiate_type_def(&type_name, &arg_tys) else {
                    return Err(name_error("type is referenced before it is resolved"));
                };
                Ok(ty)
            }
            NameClass::Var(id) => {
                if !args.is_empty() {
                    return Err(name_error("a type variable takes no type arguments"));
                }
                Ok(self.types_mut().type_var(id))
            }
            NameClass::Unknown => Err(name_error("unknown type name")),
        }
    }

    fn classify_name(
        &mut self,
        namespace: Namespace,
        path: &[String],
        arity: usize,
        scope: &mut TypeScope<'_>,
    ) -> NameClass {
        if let [name] = path {
            if let Some(entry) = find_constructor(name) {
                return NameClass::Builtin(entry);
            }
            if let Some(&id) = scope.vars.get(name) {
                return NameClass::Var(id);
            }
        }
        if let Some(type_name) = self.reference_type(namespace, path, arity) {
            return NameClass::Named(type_name);
        }
        if let [name] = path
            && name.chars().count() == 1
        {
            let next = TypeVarId(scope.vars.len() as u32);
            let id = *scope.vars.entry(name.clone()).or_insert(next);
            return NameClass::Var(id);
        }
        NameClass::Unknown
    }

    /// Whether `args` are exactly a declaration's own parameters, in order:
    /// the only arguments with which a member of a recursive cycle may name
    /// a member, since any other wraps each unrolling once more.
    fn passes_own_parameters(&mut self, args: &[Ty]) -> bool {
        args.iter()
            .enumerate()
            .all(|(index, arg)| *arg == self.types_mut().type_var(TypeVarId(index as u32)))
    }

    fn warn_numeric_literal_type(&mut self, literal: &str) {
        self.note_warning_once(Diagnostic::warning(
            codes::TYPE_NUMERIC_LITERAL_WIDENED,
            format!(
                "`{literal}` is not a type; a numeric literal in type position means its kind — use a pattern or a guard to filter values"
            ),
            Span::DUMMY,
        ));
    }

    /// The keys one map type entry writes, each with whether it is optional.
    ///
    /// A literal atom or int key names a field, required unless the entry
    /// wraps it in `optional(…)`. It is read off the syntactic literal rather
    /// than resolved to a `Ty`: the lattice keeps no numeric singletons
    /// (`Types::as_int_singleton` is always `None`, by design), so a `Ty`
    /// built from an `IntLit` has already forgotten the literal's value.
    ///
    /// Any other key is a type, and the entry reads as optional pairs, as
    /// Elixir's type checker does: the atoms the type names are optional
    /// fields, and every other kind of key it covers is a domain. A key that
    /// is no kind of key, such as a type variable, is refused.
    fn resolve_map_keys(
        &mut self,
        namespace: Namespace,
        pair: &MapTypePair,
        scope: &mut TypeScope<'_>,
    ) -> Result<Vec<(MapTypeKey, bool)>, TypeExprError> {
        match &pair.key {
            TypeExpr::AtomLit(name) => Ok(vec![(MapTypeKey::Literal(MapKey::Atom(name.clone())), pair.optional)]),
            TypeExpr::IntLit(value) => Ok(vec![(MapTypeKey::Literal(MapKey::Int(*value)), pair.optional)]),
            key_expr => {
                let key = self.resolve_ty(namespace, key_expr, scope)?;
                let Some(kinds) = self.types_mut().map_key_kinds(&key) else {
                    return Err(TypeExprError {
                        msg: "a map type key must be a literal or a type of keys; \
                              a type variable or a protocol is not a kind of key"
                            .to_string(),
                        span: match key_expr {
                            TypeExpr::Name { span, .. } => *span,
                            _ => Span::DUMMY,
                        },
                    });
                };
                let atoms = kinds.atoms.into_iter().map(MapTypeKey::Literal);
                let domains = kinds.domains.into_iter().map(MapTypeKey::Domain);
                Ok(atoms.chain(domains).map(|key| (key, true)).collect())
            }
        }
    }
}
