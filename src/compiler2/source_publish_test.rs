use std::cell::RefCell;
use std::rc::Rc;

use super::super::identity::{FunctionBody, FunctionSource};
use super::super::quoted_surface::read_compiler_fragment_surface;
use super::super::source_publish::{ScopePublication, publish_scope};
use super::super::source_test::quoted_tokens;
use super::super::{
    FunctionId, Job, ModuleId, Namespace, NamespaceSymbol, QuotedSourceBuilder, QuotedSourceHeap, QuotedSourceMetadata,
    QuotedSourceRoot, ScopeSnapshot, World, parse_quoted_program,
};
use crate::telemetry::{Capture, ConfiguredTelemetry};
use fz_engine::DriveOutcome;

fn meta() -> QuotedSourceMetadata {
    QuotedSourceMetadata::default()
}

fn function_form(
    builder: &QuotedSourceBuilder,
    name: &str,
    body: fz_runtime::any_value::Stored,
) -> fz_runtime::any_value::Stored {
    let head = builder.call(name, &meta(), &[]);
    let do_kw = builder.keyword("do", body);
    let kw = builder.list(&[do_kw]);
    builder.call("def", &meta(), &[head, kw])
}

fn compiler_define_form(
    builder: &QuotedSourceBuilder,
    source: fz_runtime::any_value::Stored,
    env: fz_runtime::any_value::Stored,
) -> fz_runtime::any_value::Stored {
    let compiler = builder.alias(&meta(), &["Fz", "Compiler"]);
    let callee_tail = builder.list(&[compiler, builder.atom("define")]);
    let callee = builder.ast_node(builder.atom("."), &meta(), callee_tail);
    builder.call_callee(callee, &meta(), &[source, env])
}

fn root_list(builder: &QuotedSourceBuilder, items: &[fz_runtime::any_value::Stored]) -> QuotedSourceRoot {
    builder.root(builder.list(items))
}

#[derive(Clone)]
struct MacroExpansionRecord {
    function: super::super::FunctionId,
}

struct MacroExpansionCapture(Rc<RefCell<Vec<MacroExpansionRecord>>>);

impl MacroExpansionCapture {
    fn new() -> Self {
        Self(Rc::new(RefCell::new(Vec::new())))
    }

    fn install(&self, telemetry: &ConfiguredTelemetry) {
        let records = Rc::clone(&self.0);
        telemetry.attach_raw_event3::<World, super::super::FunctionId, QuotedSourceRoot, _>(
            &["fz", "compiler2", "macro", "expanded"],
            move |_, _, _, _, function, _| {
                records.borrow_mut().push(MacroExpansionRecord { function: *function });
            },
        );
    }

    fn all(&self) -> Vec<MacroExpansionRecord> {
        self.0.borrow().clone()
    }
}

fn publish_compiler_fragment_scope(
    world: &mut World,
    tel: &ConfiguredTelemetry,
    owner: super::super::SourceOwner,
    root: &QuotedSourceRoot,
) -> ScopePublication {
    let source_map = world.source_map();
    let surface = read_compiler_fragment_surface(root, &source_map.borrow()).expect("compiler fragment surface");
    publish_scope(
        world,
        tel,
        None,
        owner,
        ScopeSnapshot::module(ModuleId::GLOBAL, Namespace::default()),
        &surface,
    )
    .expect("publish compiler fragment scope")
}

fn grouped_function_root(
    world: &World,
    owner: super::super::SourceOwner,
    tel: &ConfiguredTelemetry,
) -> QuotedSourceRoot {
    let source_map = world.source_map();
    let version = world.source_version(owner).expect("submitted source version");
    let root = parse_quoted_program(&source_map.borrow(), version, tel).expect("quoted parse");
    let items = root.cursor().list_items().expect("top-level items");
    let item_roots = items.into_iter().map(|item| item.root()).collect::<Vec<_>>();
    root.interned_list_subroot(&item_roots)
}

#[test]
fn compiler_service_define_publishes_function_source_and_threads_namespace_forward() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "compiler2"]);

    let mut world = World::new();
    let code = world.submit_code(Some("compiler-service.fz".to_string()), String::new());
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();

    let foo = function_form(&builder, "foo", builder.int(41));
    let service = compiler_define_form(&builder, foo, builder.map(&[]));
    let bar_body = builder.call("foo", &meta(), &[]);
    let bar = function_form(&builder, "bar", bar_body);
    let root = root_list(&builder, &[service, bar]);
    let publication = publish_compiler_fragment_scope(&mut world, &tel, code, &root);
    let ScopePublication::Complete { outputs, .. } = publication else {
        panic!("compiler-service scope should not block");
    };

    let _ = &outputs;
    let foo_id = world.reference_function(ModuleId::GLOBAL, "foo", 0);
    let bar_id = world.reference_function(ModuleId::GLOBAL, "bar", 0);
    // The walk publishes each function's source as it reaches the definition.
    assert!(
        world.function_source(foo_id).is_some(),
        "Fz.Compiler.define should be the source-publication point for foo/0",
    );
    assert!(
        world.function_source(bar_id).is_some(),
        "literal function forms should also publish through the compiler-service path",
    );
    assert_eq!(
        capture.count(&["fz", "compiler2", "compiler_service", "define"]),
        2,
        "both the explicit service form and the literal function form should cross the compiler-service boundary",
    );
    let bar_source = world.function_source(bar_id).expect("bar source");
    let foo_source = world.function_source(foo_id).expect("foo source");
    assert_eq!(
        world.lookup_namespace(foo_source.namespace(), "foo"),
        Some(NamespaceSymbol::Function(foo_id)),
        "a service-defined function should capture a namespace that includes its own binding",
    );
    assert_eq!(
        world.lookup_namespace(bar_source.namespace(), "foo"),
        Some(NamespaceSymbol::Function(foo_id)),
        "the service-updated namespace should be visible to later source forms",
    );
}

#[test]
fn compiler_service_define_and_direct_source_publish_identical_raw_function_facts() {
    let tel = ConfiguredTelemetry::new();
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let foo = function_form(&builder, "foo", builder.int(41));
    let env = builder.map(&[]);

    let mut direct_world = World::new();
    let direct_code = direct_world.submit_code(Some("direct.fz".to_string()), String::new());
    let direct_root = root_list(&builder, std::slice::from_ref(&foo));
    let direct_publication = publish_compiler_fragment_scope(&mut direct_world, &tel, direct_code, &direct_root);

    let mut service_world = World::new();
    let service_code = service_world.submit_code(Some("service.fz".to_string()), String::new());
    let service_root = root_list(&builder, &[compiler_define_form(&builder, foo, env)]);
    let service_publication = publish_compiler_fragment_scope(&mut service_world, &tel, service_code, &service_root);

    let ScopePublication::Complete {
        outputs: direct_outputs,
        ..
    } = direct_publication
    else {
        panic!("direct publication should complete");
    };
    let ScopePublication::Complete {
        outputs: service_outputs,
        ..
    } = service_publication
    else {
        panic!("compiler-service publication should complete");
    };

    let direct_id = direct_world.reference_function(ModuleId::GLOBAL, "foo", 0);
    let service_id = service_world.reference_function(ModuleId::GLOBAL, "foo", 0);
    assert_eq!(
        direct_id, service_id,
        "both entry paths should mint the same function identity"
    );
    assert_eq!(
        direct_outputs, service_outputs,
        "direct source and compiler-service publication should emit the same fact keys",
    );

    // These functions are never demanded, so the raw source each scope walk
    // published is what the comparison reads.
    let direct_source = direct_world.function_source(direct_id).expect("direct function source");
    let service_source = service_world
        .function_source(service_id)
        .expect("service function source");
    assert_eq!(direct_source.owner_module, service_source.owner_module);
    assert_eq!(direct_source.namespace(), service_source.namespace());
    assert_eq!(direct_source.variadic, service_source.variadic);
    assert_eq!(
        direct_source.declared_root().unwrap().key(),
        service_source.declared_root().unwrap().key()
    );
    assert_eq!(
        world_lookup(&direct_world, direct_source.namespace(), "foo"),
        world_lookup(&service_world, service_source.namespace(), "foo"),
        "both entry paths should capture the same namespace self-binding",
    );
}

fn world_lookup(world: &World, namespace: Namespace, name: &str) -> Option<NamespaceSymbol> {
    world.lookup_namespace(namespace, name)
}

#[test]
fn compiler_service_define_groups_single_function_source_before_define_function() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let code = world.submit_code(Some("compiler-service-single.fz".to_string()), String::new());
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();

    let foo = function_form(&builder, "foo", builder.int(42));
    let service = compiler_define_form(&builder, foo, builder.map(&[]));
    let root = root_list(&builder, &[service]);
    let publication = publish_compiler_fragment_scope(&mut world, &tel, code, &root);
    assert!(matches!(publication, ScopePublication::Complete { .. }));

    let foo_id = world.reference_function(ModuleId::GLOBAL, "foo", 0);
    assert!(
        world.demand(Job::DefineFunction(foo_id)),
        "explicit compiler service source should be definable after publication",
    );
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "Fz.Compiler.define should group a single function form before DefineFunction decodes it",
    );
}

#[test]
fn compiler_service_define_preserves_long_doc_binview_payloads() {
    let source = r#"
@doc "Removes the first matching left-side item for each item in the right list."
@spec subtract([a], [a]) :: [a]
def subtract(left, []), do: left
def subtract(left, [item | rest]), do: subtract(delete_first(left, item), rest)
"#;
    let tel = ConfiguredTelemetry::new();

    let mut direct_world = World::new();
    let direct_code = direct_world.submit_code(Some("direct-long-doc.fz".to_string()), source.to_string());
    let grouped = grouped_function_root(&direct_world, direct_code, &tel);
    let grouped_items = grouped.cursor().list_items().expect("grouped items");
    let grouped_item_roots = grouped_items.iter().map(|item| item.root()).collect::<Vec<_>>();
    let direct_publication = publish_compiler_fragment_scope(
        &mut direct_world,
        &tel,
        direct_code,
        &grouped.interned_list_subroot(&grouped_item_roots),
    );
    assert!(matches!(direct_publication, ScopePublication::Complete { .. }));
    let direct_id = direct_world.reference_function(ModuleId::GLOBAL, "subtract", 2);
    assert!(direct_world.demand(Job::DefineFunction(direct_id)));
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut direct_world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "raw grouped compiler fragments should decode long binview-backed @doc payloads"
    );

    let mut service_world = World::new();
    let service_code = service_world.submit_code(Some("service-long-doc.fz".to_string()), source.to_string());
    let service_grouped = grouped_function_root(&service_world, service_code, &tel);
    let builder = service_grouped.builder();
    let site = crate::compiler2::env_projection::CallSite::locate(None, &service_world.source_map().borrow());
    let env = service_world.project_env_value(
        &builder,
        ScopeSnapshot::module(ModuleId::GLOBAL, Namespace::default()),
        crate::compiler2::quoted_expander::ExpansionContext::Expression,
        &site,
    );
    let service_root = builder.root(builder.list(&[compiler_define_form(&builder, service_grouped.root(), env)]));
    let service_publication = publish_compiler_fragment_scope(&mut service_world, &tel, service_code, &service_root);
    assert!(matches!(service_publication, ScopePublication::Complete { .. }));
    let service_id = service_world.reference_function(ModuleId::GLOBAL, "subtract", 2);
    assert!(service_world.demand(Job::DefineFunction(service_id)));
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut service_world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "Fz.Compiler.define should preserve long binview-backed @doc payloads across the compiler-service boundary"
    );
}

#[test]
fn compiler_service_define_inside_a_function_body_has_no_source_publication_authority() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "compiler2"]);

    let mut world = World::new();
    let code = world.submit_code(Some("compiler-service-body.fz".to_string()), String::new());
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();

    let sneaky = function_form(&builder, "sneaky", builder.int(42));
    let body_service = compiler_define_form(&builder, sneaky, builder.map(&[]));
    let main = function_form(&builder, "main", body_service);
    let root = root_list(&builder, &[main]);
    let publication = publish_compiler_fragment_scope(&mut world, &tel, code, &root);
    let ScopePublication::Complete { outputs, .. } = publication else {
        panic!("function-body compiler-service shape should not block source publication");
    };

    let _ = &outputs;
    let main_id = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let sneaky_id = world.reference_function(ModuleId::GLOBAL, "sneaky", 0);
    // The walk publishes each function's source as it reaches the definition,
    // so presence/absence of that source stands in for the
    // old FunctionSource output assertion.
    assert!(
        world.function_source(main_id).is_some(),
        "the containing function should publish normally",
    );
    assert!(
        world.function_source(sneaky_id).is_none(),
        "compiler-service-shaped calls inside runtime bodies must not publish source facts",
    );
    assert!(
        world.function_source(sneaky_id).is_none(),
        "runtime-body calls should not receive source-production authority",
    );
    assert_eq!(
        capture.count(&["fz", "compiler2", "compiler_service", "define"]),
        2,
        "only the literal main/0 source publication and the program entry that wraps it should cross the compiler-service boundary",
    );
}

#[test]
fn source_publication_expands_item_macros_as_scope_fragments() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let macro_expansions = MacroExpansionCapture::new();
    macro_expansions.install(&tel);
    let mut world = World::new();
    let code = world.submit_code(
        Some("item-macro.fz".to_string()),
        r#"
defmacro make_answer() do
  source = {:def, [], [{:answer, [], []}, [{:do, 42}]]}

  quote do
    Fz.Compiler.define(
      unquote(source),
      unquote(__CALLER__)
    )
  end
end

make_answer()

def main(), do: answer()
"#
        .to_string(),
    );

    assert!(world.demand(Job::ScopeCode(code)), "code scoping should be demandable");
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "source publication should expand item macros and apply returned source forms",
    );

    let answer = world.reference_function(ModuleId::GLOBAL, "answer", 0);
    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let make_answer = world.reference_function(ModuleId::GLOBAL, "make_answer", 0);
    // The walk publishes the source of every definition it reaches, including
    // spliced ones; that source proves the item macro's
    // returned source was published.
    let answer_source = world
        .function_source(answer)
        .expect("item macro should publish the function source it returned");
    assert_eq!(
        answer_source.owner, code,
        "the returned function must retain the item macro call's lexical publishing owner"
    );
    assert!(
        world.function_source(main).is_some(),
        "later source forms should publish after item macro expansion updates the namespace",
    );
    assert_eq!(
        macro_expansions
            .all()
            .into_iter()
            .filter(|event| event.function == make_answer)
            .count(),
        1,
        "one logical item-macro call should execute once even when its scope job blocks and retries",
    );
}

#[test]
fn source_publication_accepts_raw_compiler_fragments_from_item_macros() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let code = world.submit_code(
        Some("item-macro-raw-fragment.fz".to_string()),
        r#"
defmacro make_answer() do
  {:def, [], [{:answer, [], []}, [{:do, 42}]]}
end

make_answer()

def main(), do: answer()
"#
        .to_string(),
    );

    assert!(world.demand(Job::ScopeCode(code)), "code scoping should be demandable");
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "item macros returning raw compiler fragments should publish those definitions"
    );

    let answer = world.reference_function(ModuleId::GLOBAL, "answer", 0);
    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    // The walk publishes the source of every definition it reaches, including
    // the ones a raw compiler fragment spliced into the scope.
    assert!(
        world.function_source(answer).is_some(),
        "raw compiler fragments returned from item macros should publish answer/0",
    );
    assert!(
        world.function_source(main).is_some(),
        "later source forms should still see names introduced by the raw fragment",
    );
}

#[test]
fn an_item_macros_block_publishes_each_of_its_statements_as_a_definition() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let code = world.submit_code(
        Some("item-macro-block.fz".to_string()),
        r#"
defmacro make_three() do
  inner = quote do
    def a(), do: 1
    def b(), do: 2
  end
  quote do
    unquote(inner)
    def c(), do: 3
  end
end

make_three()

def main(), do: a() + b() + c()
"#
        .to_string(),
    );

    assert!(world.demand(Job::ScopeCode(code)), "code scoping should be demandable");
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "a block returned at item level is its statements, each an item"
    );

    // The block holds a block: every statement of both is a definition of the
    // scope the macro was called in.
    for name in ["a", "b", "c"] {
        let function = world.reference_function(ModuleId::GLOBAL, name, 0);
        assert!(
            world.function_source(function).is_some(),
            "the block's `def {name}/0` should be published",
        );
    }
}

#[test]
fn source_publication_defers_local_macro_expansion_until_function_demand() {
    let tel = ConfiguredTelemetry::new();
    let macro_expansions = MacroExpansionCapture::new();
    macro_expansions.install(&tel);
    let expanded_functions = Rc::new(RefCell::new(Vec::new()));
    let expanded_function_sink = Rc::clone(&expanded_functions);
    tel.attach_raw_event2::<World, super::super::FunctionId, _>(
        &["fz", "compiler2", "function", "source", "expanded"],
        move |_, _, _, _, function| expanded_function_sink.borrow_mut().push(*function),
    );
    let mut world = World::new();
    let mut sessions = super::super::pull::ProductSessions::default();
    let code = world.submit_code(
        Some("macro_inc.fz".to_string()),
        include_str!("../../fixtures/01533_macro_inc.fz").to_string(),
    );

    assert!(world.demand(Job::ScopeCode(code)), "code scoping should be demandable");
    assert!(
        matches!(
            super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "source publication should complete without expanding ordinary function bodies",
    );

    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let inc = world.reference_function(ModuleId::GLOBAL, "inc", 1);
    let double = world.reference_function(ModuleId::GLOBAL, "double", 1);
    // The walk publishes the raw source as it reaches the definition, with the
    // body-local macro calls still unexpanded.
    let source = world
        .function_source(main)
        .expect("main source should be published at scope time");
    let tokens = quoted_tokens(source.declared_root().unwrap());
    assert!(
        tokens.iter().any(|token| token == "inc") && tokens.iter().any(|token| token == "double"),
        "raw function source should retain macro calls until the function is demanded; tokens={tokens:?}",
    );
    assert!(
        world.expanded_function_source(main).is_none(),
        "an undemanded function publishes no expanded body, only its raw source",
    );
    let body_macro_expanded_before = macro_expansions
        .all()
        .into_iter()
        .filter(|event| event.function == inc || event.function == double)
        .count();
    assert_eq!(
        body_macro_expanded_before, 0,
        "ScopeCode should not expand body-local macros for an undemanded function",
    );
    assert_eq!(
        expanded_functions
            .borrow()
            .iter()
            .filter(|function| **function == main)
            .count(),
        0,
        "ScopeCode should not stage expanded function source for an undemanded function",
    );

    assert!(
        world.demand(Job::DefineFunction(main)),
        "the function should be demandable"
    );
    assert!(
        matches!(
            super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "demanding the function should stage its expanded source and define it",
    );

    let expanded = world
        .expanded_function_source(main)
        .expect("the demanded function should materialize staged expanded source");
    let tokens = quoted_tokens(expanded.declared_root().unwrap());
    assert!(
        tokens.iter().any(|token| token == "+") && tokens.iter().any(|token| token == "*"),
        "expanded source should contain the operators returned by the macros; tokens={tokens:?}",
    );
    assert!(
        !tokens.iter().any(|token| token == "inc" || token == "double"),
        "macro calls should not survive in staged expanded function source; tokens={tokens:?}",
    );
    let macro_expanded = macro_expansions.all();
    let body_macro_expanded = macro_expanded
        .iter()
        .filter(|event| event.function == inc || event.function == double)
        .count();
    assert_eq!(
        body_macro_expanded, 4,
        "each of the four body-local macro call sites should execute once across blocked retries",
    );
    let main_expanded = expanded_functions
        .borrow()
        .iter()
        .filter(|function| **function == main)
        .count();
    assert_eq!(
        main_expanded, 1,
        "the demanded function should stage its expanded source exactly once",
    );
}

#[test]
fn source_publication_defers_source_sugar_rewrite_until_function_demand() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let mut world = World::new();
    let mut sessions = super::super::pull::ProductSessions::default();
    let code = world.submit_code(
        Some("source-sugar.fz".to_string()),
        r#"
def main() do
  add = &(&1 + &2)
  classify = fn
    0 -> :zero
    n when n > 0 -> :pos
    _ -> :other
  end
  list = [1, 2] ++ [3] -- [1]
  text = "foo" <> "bar"
  range = length(list)..5//2
  1 |> case do
    1 -> {add.(20, 22), classify.(0), list, text, range}
  end
end
"#
        .to_string(),
    );

    assert!(
        world.demand(Job::ScopeCode(code)),
        "source scoping should be demandable"
    );
    assert!(
        matches!(
            super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "source publication should not rewrite source-only sugars inside ordinary functions",
    );

    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    // The walk publishes the raw, unrewritten source; the sugar rewrite waits
    // for a consumer to demand the body.
    let source = world
        .function_source(main)
        .expect("main source should be published at scope time");
    let tokens = quoted_tokens(source.declared_root().unwrap());
    for sugar in ["|>", "&", "++", "--", "<>", "..", "//"] {
        assert!(
            tokens.iter().any(|token| token == sugar),
            "raw FunctionSource should retain source-only sugar `{sugar}` before demand; tokens={tokens:?}",
        );
    }
    assert!(
        world.demand(Job::DefineFunction(main)),
        "the function should be demandable"
    );
    assert!(
        matches!(
            super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "demanding the function should rewrite sugars into staged expanded source",
    );
    let expanded = world
        .expanded_function_source(main)
        .expect("the demanded function should materialize staged expanded source");
    let tokens = quoted_tokens(expanded.declared_root().unwrap());
    for sugar in ["|>", "&", "<>", "..", "//", "not in"] {
        assert!(
            !tokens.iter().any(|token| token == sugar),
            "expanded function source should not retain source-only sugar `{sugar}`; tokens={tokens:?}",
        );
    }
    for rewritten in ["case", "Kernel", "++", "--", "<<>>", "Range", "new"] {
        assert!(
            tokens.iter().any(|token| token == rewritten),
            "expanded function source should contain rewritten form token `{rewritten}`; tokens={tokens:?}",
        );
    }
}

#[test]
fn definition_heads_are_not_source_sugar_but_their_bodies_are() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::super::pull::ProductSessions::default();
    let code = world.submit_code(
        Some("operator-definition-expansion.fz".to_string()),
        "defmodule Join do\n  def left <> right, do: left <> right\nend\n".to_string(),
    );

    assert!(matches!(
        super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved
    ));
    assert!(world.demand(Job::ScopeCode(code)));
    assert!(matches!(
        super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved
    ));

    let join_module = world.reference_module(crate::modules::identity::ModuleName::parse_dotted("Join").unwrap());
    assert!(world.demand(Job::DefineModule(join_module)));
    assert!(matches!(
        super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved
    ));

    let join = world.reference_function(join_module, "<>", 2);
    assert!(world.demand(Job::DefineFunction(join)));
    assert!(matches!(
        super::super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved
    ));
    assert!(world.function_defined_revision(join).is_some());

    let expanded = world
        .expanded_function_source(join)
        .expect("the demanded operator definition should retain expanded source");
    let tokens = quoted_tokens(expanded.declared_root().unwrap());
    assert_eq!(
        tokens.iter().filter(|token| token.as_str() == "<>").count(),
        1,
        "the definition head stays symbolic while its body becomes a binary construction; tokens={tokens:?}",
    );
    assert!(tokens.iter().any(|token| token == "<<>>"));
}

#[cfg(test)]
mod identity_tests {
    use super::super::*;

    #[test]
    fn a_protocol_impl_is_the_module_its_concatenated_name_is() {
        let mut world = World::new();
        let a = world.reference_module(ModuleName::parse_dotted("A").unwrap());
        let bc = world.reference_module(ModuleName::parse_dotted("B.C").unwrap());
        let ab = world.reference_module(ModuleName::parse_dotted("A.B").unwrap());
        let c = world.reference_module(ModuleName::parse_dotted("C").unwrap());
        let named = world.reference_module(ModuleName::parse_dotted("A.B.C").unwrap());
        let left = world.reference_protocol_impl_module(a, bc);
        let right = world.reference_protocol_impl_module(ab, c);
        assert_eq!(left, named, "`defimpl A, for: B.C` is the module `A.B.C`, as in Elixir");
        assert_eq!(
            right, named,
            "`defimpl A.B, for: C` is the same module: one atom, one module"
        );
        assert_eq!(world.module_name(left).unwrap().atom_name(), "Elixir.A.B.C");
    }

    #[test]
    fn module_reservation_and_definition_preserve_the_same_source_path() {
        let tel = crate::telemetry::ConfiguredTelemetry::new();
        let mut sources = crate::source::SourceMap::new();
        let version = sources.add_code(Some("path.fz"), "defmodule A.B do\nend\n");
        let source = super::super::super::parse_quoted_program(&sources, version, &tel).unwrap();
        let raw = super::super::super::quoted_surface::read_scope_surface(&source, &sources).unwrap();
        let ScopeForm::MacroCall(call) = &raw.forms[0] else {
            panic!("source module macro");
        };
        let Some(ReservedSourceDefinition::Module { name: reserved }) =
            reserved_source_definition(&call.source, &sources).unwrap()
        else {
            panic!("reserved module");
        };
        let expanded = super::super::super::quoted_surface::read_compiler_fragment_surface(&source, &sources).unwrap();
        let ScopeForm::Module(module) = &expanded.forms[0] else {
            panic!("decoded module");
        };
        let expected = ModuleName::from_segments(vec!["A".into(), "B".into()]);
        assert_eq!(reserved, expected);
        assert_eq!(module.name, expected);
    }

    #[test]
    fn declared_and_protocol_impl_modules_keep_their_full_paths() {
        let mut world = World::new();
        let parent = world.reference_module(ModuleName::from_segments(vec!["Parent".into()]));
        let flat = ModuleName::from_segments(vec!["A.B".into()]);
        let nested = ModuleName::from_segments(vec!["A".into(), "B".into()]);
        let flat_id = reference_declared_module(&mut world, parent, &flat);
        let nested_id = reference_declared_module(&mut world, parent, &nested);
        assert_ne!(flat_id, nested_id);
        assert_eq!(
            world.module_name(flat_id).unwrap().dotted(),
            world.module_name(nested_id).unwrap().dotted()
        );

        let protocol = world.reference_module(ModuleName::from_segments(vec!["Protocol".into()]));
        let left = world.reference_module(ModuleName::from_segments(vec!["Left".into(), "Box".into()]));
        let right = world.reference_module(ModuleName::from_segments(vec!["Right".into(), "Box".into()]));
        let left_impl = world.reference_protocol_impl_module(protocol, left);
        let right_impl = world.reference_protocol_impl_module(protocol, right);
        assert_ne!(
            left_impl, right_impl,
            "targets with distinct paths name distinct impl modules"
        );
        assert_eq!(
            world.module_name(left_impl).unwrap(),
            &ModuleName::from_segments(vec!["Protocol".into(), "Left".into(), "Box".into()])
        );
        assert_eq!(
            world.module_name(right_impl).unwrap(),
            &ModuleName::from_segments(vec!["Protocol".into(), "Right".into(), "Box".into()])
        );
    }

    #[test]
    fn a_declaration_binds_only_what_elixirs_defmodule_binds() {
        let mut world = World::new();
        let root = ModuleId::GLOBAL;
        let m = world.reference_module(ModuleName::from_segments(vec!["M".into()]));
        let single = ModuleName::from_segments(vec!["Pt".into()]);
        let dotted = ModuleName::from_segments(vec!["Geo".into(), "Pt".into()]);

        let declared = reference_declared_module(&mut world, root, &single);
        assert_eq!(
            declared_module_binding(&mut world, root, &single, declared),
            Some(("Pt".to_string(), declared)),
            "a single-segment name binds itself"
        );

        let declared = reference_declared_module(&mut world, root, &dotted);
        assert_eq!(
            declared_module_binding(&mut world, root, &dotted, declared),
            None,
            "a dotted name declared at the root binds nothing"
        );

        let nested = ModuleName::from_segments(vec!["H".into(), "T".into()]);
        let declared = reference_declared_module(&mut world, m, &nested);
        let first = world.reference_child_module(m, "H");
        assert_ne!(first, declared);
        assert_eq!(
            declared_module_binding(&mut world, m, &nested, declared),
            Some(("H".to_string(), first)),
            "a dotted name nested in a module binds its first segment to the parent's child"
        );
    }
}

/// How many distinct sources the walk publishes for the top-level function
/// `name/arity` while it scopes `source`.
fn publications_of(source: &str, name: &str, arity: usize) -> usize {
    let tel = ConfiguredTelemetry::new();
    let publications = Rc::new(RefCell::new(Vec::<(FunctionId, FunctionBody)>::new()));
    let observed = Rc::clone(&publications);
    tel.attach_raw_event3::<World, FunctionId, FunctionSource, _>(
        &["fz", "compiler2", "compiler_service", "define"],
        move |_, _, _, _, function, source| observed.borrow_mut().push((*function, source.body.clone())),
    );
    let mut world = World::new();
    let code = world.submit_code(Some("clauses.fz".to_string()), source.to_string());
    assert!(world.demand(Job::ScopeCode(code)), "code scoping should be demandable");
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "the program should scope"
    );
    let function = world.reference_function(ModuleId::GLOBAL, name, arity);
    let mut distinct = Vec::new();
    for (published, body) in publications.borrow().iter() {
        if *published == function && !distinct.contains(body) {
            distinct.push(body.clone());
        }
    }
    distinct.len()
}

const CLAUSE_MACRO: &str = r#"
defmacro clause(value) do
  quote do
    def t(unquote(value)), do: unquote(value)
  end
end
"#;

#[test]
fn a_function_defined_in_one_item_is_published_once() {
    let source = format!("{CLAUSE_MACRO}\nclause(1)\n\ndef main(), do: t(1)\n");
    assert_eq!(publications_of(&source, "t", 1), 1);
}

#[test]
fn a_function_is_published_again_for_each_later_item_that_adds_clauses() {
    let source = format!("{CLAUSE_MACRO}\nclause(1)\nclause(2)\nclause(3)\n\ndef main(), do: t(1) + t(2) + t(3)\n");
    assert_eq!(
        publications_of(&source, "t", 1),
        3,
        "the first item publishes the function and each item after it publishes it with its clauses joined"
    );
}

#[test]
fn clauses_written_after_the_last_item_that_adds_clauses_publish_with_it() {
    let source =
        format!("{CLAUSE_MACRO}\nclause(1)\ndef t(2), do: 2\nclause(3)\ndef t(_), do: 0\n\ndef main(), do: t(1)\n");
    assert_eq!(
        publications_of(&source, "t", 1),
        1,
        "the walk holds a function while a written clause of it is still to come"
    );
}

/// Whether the walk of `text` reads `small/1` as a type predicate.
fn small_is_a_type_predicate(text: &str) -> bool {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let code = world.submit_code(Some("predicate.fz".to_string()), text.to_string());
    let root = grouped_function_root(&world, code, &tel);
    let ScopePublication::Complete { .. } = publish_compiler_fragment_scope(&mut world, &tel, code, &root) else {
        panic!("nothing in the source should block the walk");
    };
    let small = world.reference_function(ModuleId::GLOBAL, "small", 1);
    let source = world.function_source(small).expect("the walk publishes small/1");
    source.type_predicate.is_some()
}

#[test]
fn a_function_whose_clauses_were_written_in_two_scopes_is_no_type_predicate() {
    // A predicate is read from its source as written, against one namespace.
    // With an alias between the clauses, one namespace would misread one of
    // them.
    let first = "@spec small(integer) :: true\ndef small(x) when is_integer(x), do: true\n";
    let last = "@spec small(any) :: false\ndef small(_), do: false\n";
    assert!(small_is_a_type_predicate(&format!("{first}{last}")));
    assert!(!small_is_a_type_predicate(&format!(
        "{first}alias String, as: Text\n{last}"
    )));
}

#[test]
fn an_extern_declared_again_is_refused_and_not_joined() {
    // An extern is one declaration with no clauses, so nothing joins it.
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let mut world = World::new();
    let extern_abs = "extern \"C\" defp abs(integer) :: integer\n";
    let text = format!("{extern_abs}alias String, as: Text\n{extern_abs}");
    let code = world.submit_code(Some("externs.fz".to_string()), text);
    let root = grouped_function_root(&world, code, &tel);
    let surface = read_compiler_fragment_surface(&root, &world.source_map().borrow()).expect("fragment surface");
    let scope = ScopeSnapshot::module(ModuleId::GLOBAL, Namespace::default());
    assert!(publish_scope(&mut world, &tel, None, code, scope, &surface).is_err());
    let refused = capture.last(&["fz", "diag", "error"]).expect("a diagnostic");
    assert_eq!(
        crate::compiler2::drive_harness::metadata_str(&refused, "message"),
        "extern abs/1 already defined as extern"
    );
}
