use crate::dispatch_matrix::demand::DispatchDemand;

use super::body::HandlerBinds;
use super::definition_time;
use super::identity::{DeclaredCallableKind, Raised};
use super::keying::{BodyKeying, InputDemand};
use super::namespace::Rival;
use super::types::ClosureTarget;
use super::world::{BareUser, ImportConflict};
use super::{
    FactKey, FunctionBody, FunctionSource, Job, ModuleId, ModuleInterface, Namespace, NamespaceSymbol, RootId,
    TypeName, Types, World, parse_quoted_program,
};
use crate::ast::Attribute;
use crate::compiler2::drive::{DependencyKey, JobEffects};
use crate::compiler2::identity::FunctionId;
use crate::modules::identity::ModuleName;
use crate::telemetry::sink::NullTelemetry;
use crate::telemetry::{Capture, ConfiguredTelemetry};
use fz_engine::DriveOutcome;
use fz_engine::FactUse;
use fz_runtime::failure::{EXCEPTION_FIELD, RaiseKind};
use std::cell::Cell;
use std::rc::Rc;

#[test]
fn private_extern_is_lexically_callable_but_absent_from_module_interface() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let owner = world.submit_code(
        Some("private-extern.fz".to_string()),
        "defmodule PrivateForeign do\n  extern \"C\" defp abs(c_int) :: c_int\n  def call_abs(value), do: abs(value)\nend\n"
            .to_string(),
    );
    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let module = world.reference_module(crate::modules::identity::ModuleName::parse_dotted("PrivateForeign").unwrap());
    assert!(world.demand(Job::DefineModule(module)));
    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));

    let interface = world.module_interface(module);
    assert!(
        !interface
            .callables()
            .iter()
            .any(|callable| callable.matches_name_arity("abs", 1))
    );
    let wrapper = interface
        .callables()
        .iter()
        .find(|callable| callable.matches_name_arity("call_abs", 1))
        .expect("public wrapper")
        .function;
    let namespace = world.function_source(wrapper).expect("wrapper source").namespace();
    let NamespaceSymbol::Function(private) = world
        .lookup_namespace(namespace, "abs")
        .expect("lexical private extern")
    else {
        panic!("private extern must be an ordinary function binding")
    };
    assert_eq!(world.function_ref(private).name(), "abs");
    assert_eq!(world.function_ref(private).arity, 1);
    assert!(world.function_source(private).is_some());
    let _ = owner;
}

#[test]
fn completion_claims_belong_directly_to_the_job_that_read_their_ground() {
    let mut world = World::new();
    let job = Job::IndexCode(super::SourceOwner::for_test(0));
    let fact = FactKey::CodeIndexed(super::SourceOwner::for_test(0));
    let read = FactUse::current(FactKey::ModuleDefined(ModuleId::GLOBAL));
    let completion = world.complete_job(
        job.clone(),
        JobEffects {
            reads: vec![read.clone()],
            outputs: vec![fact.clone()],
            changed: vec![fact.clone()],
            ..JobEffects::default()
        },
    );
    assert_eq!(completion.job, job);
    assert_eq!(world.job_reads(&job), crate::fast_hash::HashSet::from_iter([read]));
    assert_eq!(world.job_outputs(&job), vec![fact.clone()]);
    assert_eq!(
        world
            .work_graph
            .facts()
            .publishers(&DependencyKey::Fact(fact))
            .cloned()
            .collect::<Vec<_>>(),
        vec![crate::compiler2::drive::Derivation::of(
            job,
            crate::compiler2::drive::DerivationKey::Job
        )],
        "the production completion has one owning answer, shared by its reads and claims"
    );
}

/// The sources a run records for its callees' input slots stand on everything
/// the run read, which is what the job's own answer does: they are facts of
/// that answer, not publishers of their own holding a second copy of every
/// read. Compiled on the production path; each completion is checked as it
/// lands.
#[test]
fn incoming_input_slots_are_answers_of_the_job_that_recorded_them() {
    use crate::compiler2::drive::DerivationKey;
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, JobCompletion, RootSubmission};
    use std::cell::RefCell;

    let tel = ConfiguredTelemetry::new();
    let strays = Rc::new(RefCell::new(Vec::<String>::new()));
    let slots_seen = Rc::new(Cell::new(0_u64));
    let (stray_sink, slot_count) = (Rc::clone(&strays), Rc::clone(&slots_seen));
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, world, completion| {
            let slots = world
                .work_graph
                .output_keys(&completion.job)
                .filter(|key| matches!(key.fact(), Some(FactKey::IncomingInputSlot(_))));
            for slot in slots {
                slot_count.set(slot_count.get() + 1);
                for publisher in world.work_graph.facts().publishers(slot) {
                    if publisher.job == completion.job && publisher.key != DerivationKey::Job {
                        stray_sink.borrow_mut().push(format!("{publisher:?}"));
                    }
                }
            }
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("incoming_input_slots.fz".into()),
        text: "def inc(x), do: x + 1\n\
               def twice(x), do: inc(inc(x))\n\
               def main(), do: twice(Enum.sum([1, 2, 3]))\n"
            .into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(8));

    assert!(slots_seen.get() > 0, "the compile recorded incoming input slots");
    let strays = strays.borrow();
    assert!(
        strays.is_empty(),
        "{} incoming input slots are published by a derivation other than their job's own, e.g. {:?}",
        strays.len(),
        strays.first()
    );
}

/// The demand fact a body that forwards NOTHING and returns none of its own
/// inputs publishes: what its own clauses ask about its inputs is the whole of
/// what anything asks about them, so both dispatch halves of `InputDemand`
/// carry the same mask (fz-kdt.183) and the `returned` axis is empty
/// (fz-kdt.199).
fn unforwarded_demand(mask: Vec<DispatchDemand>) -> InputDemand {
    InputDemand {
        returned: vec![DispatchDemand::Ignore; mask.len()],
        local_dispatch: mask.clone(),
        forwarded_dispatch: mask,
    }
}

#[test]
fn production_telemetry_boundaries_are_raw_and_allocation_free() {
    let sources = [
        include_str!("drive.rs"),
        include_str!("compiler.rs"),
        include_str!("quoted_expander.rs"),
        include_str!("source_publish.rs"),
        include_str!("jobs/keying.rs"),
        include_str!("native_codegen/driver.rs"),
        include_str!("../aot_link.rs"),
        include_str!("../diag/driver.rs"),
        include_str!("../exec/runtime.rs"),
        include_str!("../ir_interp/backend.rs"),
        include_str!("../ir_interp/extern_call.rs"),
        include_str!("../parser/lexer.rs"),
        include_str!("pull.rs"),
        include_str!("product_drive.rs"),
        include_str!("jobs/runtime_demand.rs"),
    ];
    for source in sources {
        for rejected in [
            ".execute_lazy(",
            ".execute_lazy_with(",
            ".event_lazy(",
            ".span_lazy(",
            ".start_span_lazy(",
            ".stop_span_lazy(",
            ".stop_with_lazy(",
            "[\"fz\", \"compiler2\", \"dump\"",
        ] {
            assert!(!source.contains(rejected), "production telemetry contains {rejected}");
        }
        for line in source
            .lines()
            .filter(|line| line.contains("raw_event") || line.contains("raw_span"))
        {
            for rejected in [
                "metadata!",
                "measurements!",
                "format!(",
                ".collect(",
                ".to_string(",
                "Vec::",
            ] {
                assert!(!line.contains(rejected), "raw boundary transforms data: {line}");
            }
        }
        for line in source.lines().filter(|line| line.contains("Telemetry")) {
            assert!(
                !line.contains("dyn "),
                "production telemetry erases its concrete type: {line}"
            );
        }
    }
}

#[test]
fn compiler2_world_is_lifetime_free_semantic_state() {
    fn requires_static_any<T: std::any::Any>() {}

    requires_static_any::<World>();
    let _world = World::new();
}

#[test]
fn runtime_source_owner_is_stable_before_its_version_is_materialized() {
    let mut world = World::new();
    let runtime_module = world.reference_module(crate::modules::identity::ModuleName::parse_dotted("Enum").unwrap());
    let owner = world
        .runtime_module_owner(runtime_module)
        .expect("runtime bootstrap reserves every module source owner");
    let source_count = world.source_map().borrow().code_count();

    assert_eq!(world.source_version(owner), None);
    let unrelated = world.submit_code(Some("unrelated.fz".into()), "def unrelated(), do: 1\n".into());
    assert!(world.source_version(unrelated).is_some());
    assert_eq!(world.runtime_module_owner(runtime_module), Some(owner));
    assert_eq!(world.source_version(owner), None);
    assert_eq!(world.ensure_runtime_module(runtime_module), Some(owner));
    assert!(world.source_version(owner).is_some());
    assert_eq!(world.source_map().borrow().code_count(), source_count + 2);
    assert_eq!(world.ensure_runtime_module(runtime_module), Some(owner));
    assert_eq!(world.source_map().borrow().code_count(), source_count + 2);
}

#[test]
fn compiler2_world_core_mutates_without_an_observer() {
    let mut world = World::new();
    let code = world.submit_code(
        Some("observer_free_world.fz".to_string()),
        "def main(), do: 0\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);

    assert_eq!(world.code_text(code).as_ref(), "def main(), do: 0\n");
    assert_eq!(
        world.root_entry(root).function,
        world.reference_function(ModuleId::GLOBAL, "main", 0)
    );
}

#[test]
fn compiler2_execution_context_retains_the_concrete_telemetry_type() {
    fn requires_null(_: &super::drive::ExecutionContext<'_, NullTelemetry>) {}

    let tel = NullTelemetry;
    let mut world = World::new();
    let context = super::drive::ExecutionContext::new(&mut world, &tel);
    requires_null(&context);
    assert_eq!(std::mem::size_of_val(context.telemetry), 0);
}

#[test]
fn compiler2_telemetry_does_not_observe_world_when_no_handler_matches() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["unmatched"]);

    let mut world = World::new();
    world.submit_code(
        Some("unmatched_telemetry.fz".to_string()),
        "def main(), do: 0\n".to_string(),
    );
    world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);

    let type_name = TypeName {
        module: ModuleId::GLOBAL,
        name: "unobserved".to_string(),
        arity: 0,
    };
    let function = world.reference_function(ModuleId::GLOBAL, "unobserved_fn", 0);
    let queries_before = world.telemetry_query_count();
    super::drive::ExecutionContext::new(&mut world, &tel).record_function_type_refs(&function, vec![type_name.clone()]);
    super::drive::ExecutionContext::new(&mut world, &tel).record_type_def_refs(&type_name, Vec::new());
    assert_eq!(
        world.telemetry_query_count(),
        queries_before,
        "disabled telemetry must not query World to prepare type-reference events"
    );
    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    assert!(capture.is_empty());
}

#[test]
fn compiler2_execution_context_emits_after_mutation_with_an_immutable_world_borrow() {
    let tel = ConfiguredTelemetry::new();
    let saw_post_mutation = Rc::new(Cell::new(false));
    let saw_activation_inputs = Rc::new(Cell::new(false));
    let saw_noted_source = Rc::new(Cell::new(false));
    let applied_sink = Rc::clone(&saw_post_mutation);
    let activation_sink = Rc::clone(&saw_activation_inputs);
    tel.attach_raw_event2::<World, super::JobCompletion, _>(
        &["fz", "compiler2"],
        move |name, _, _, world, completion| {
            if name == ["fz", "compiler2", "activation_inputs", "defined"] {
                for activation in &completion.activation_input_changed {
                    let fact = FactKey::ActivationInputs(activation.clone());
                    assert!(world.has_fact(&fact));
                    assert!(world.fact_revision(&fact).is_some());
                    assert!(world.activation_input_alternatives(activation).is_some());
                }
                activation_sink.set(true);
            } else if name == ["fz", "compiler2", "work_graph", "applied"] {
                for change in &completion.step.changed {
                    let DependencyKey::Fact(fact) = &change.key else {
                        panic!("World completion must publish only World facts");
                    };
                    assert_eq!(world.has_fact(fact), change.new_revision.is_some());
                }
                applied_sink.set(true);
            }
        },
    );
    let noted_sink = Rc::clone(&saw_noted_source);
    tel.attach_raw_event2::<World, super::FunctionId, _>(
        &["fz", "compiler2", "function", "source", "noted"],
        move |_, _, _, world, function| {
            assert!(world.function_source(*function).is_some());
            noted_sink.set(true);
        },
    );

    let mut world = World::new();
    world.submit_code(
        Some("post_mutation_world.fz".to_string()),
        "def main(), do: 0\n".to_string(),
    );
    world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);

    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    assert!(
        saw_post_mutation.get(),
        "an applied event should expose post-mutation semantic state"
    );
    assert!(
        saw_activation_inputs.get(),
        "activation-input telemetry should expose the published fact and revision"
    );
    assert!(
        saw_noted_source.get(),
        "source-note telemetry should expose the source already stored in World"
    );
}

#[test]
#[should_panic(expected = "modules should be scoped before definition")]
fn compiler2_world_define_module_panics_for_unscoped_module() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let module = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Unscoped".into(),
    ]));

    let _ = world.define_module(module, Namespace::default(), ModuleInterface::default());
}

#[test]
#[should_panic(expected = "module interface should only be read when it exists")]
fn compiler2_world_module_interface_panics_for_unscoped_module() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let module = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Unscoped".into(),
    ]));

    let _ = world.module_interface(module);
}

/// A written module name has one meaning wherever it is written. As in
/// Elixir, a first segment the scope binds is walked from what it binds, and
/// a first segment nothing binds names the root module spelled that way —
/// so a qualifier is always a module, whether or not anything defines it.
#[test]
fn a_module_name_nothing_binds_means_the_root_module_of_that_name() {
    use crate::modules::identity::ModuleName;
    let name = |segments: &[&str]| ModuleName::from_segments(segments.iter().map(|s| s.to_string()).collect());
    let mut world = World::new();
    let geo_pt = world.reference_module(name(&["Geo", "Pt"]));
    let geo_pt_inner = world.reference_module(name(&["Geo", "Pt", "Inner"]));
    let root_pt = world.reference_module(name(&["Pt"]));
    let unbound = Namespace::default();

    assert_eq!(
        world.resolve_module_name(unbound, &name(&["Geo", "Pt"])),
        geo_pt,
        "nothing binds `Geo`, so `Geo.Pt` is the root module of that name"
    );
    assert_eq!(
        world.resolve_module_name(unbound, &name(&["Pt"])),
        root_pt,
        "`Pt` alone is the root `Pt`, never a longer name that ends in it"
    );

    let aliased = world.bind_namespace(unbound, "Pt", NamespaceSymbol::Module(geo_pt));
    assert_eq!(
        world.resolve_module_name(aliased, &name(&["Pt"])),
        geo_pt,
        "a bound first segment means what it binds"
    );
    assert_eq!(
        world.resolve_module_name(aliased, &name(&["Pt", "Inner"])),
        geo_pt_inner,
        "the remaining segments are walked from the bound module"
    );
}

#[test]
fn builtin_protocol_targets_require_the_exact_top_level_source_name() {
    use crate::modules::identity::ModuleName;
    let mut world = World::new();
    let builtin_name = ModuleName::from_segments(vec!["List".into()]);
    let qualified_name = ModuleName::from_segments(vec!["X".into(), "List".into()]);
    let builtin = world.reference_module(builtin_name);
    let qualified = world.reference_module(qualified_name.clone());
    let mut reads = Vec::new();
    let builtin_ty = world.module_impl_target_ty(builtin, &mut reads);
    let qualified_ty = world.module_impl_target_ty(qualified, &mut reads);
    assert!(
        world.types().is_disjoint(&builtin_ty, &qualified_ty),
        "a matching last segment does not make X.List the builtin List"
    );
    let predicate = world.types().runtime_type_predicate(&qualified_ty);
    assert_eq!(
        predicate.named_structs,
        crate::finite_set::FiniteSet::lit(qualified_name)
    );
    assert!(predicate.lists.shapes().is_none());
    assert!(
        reads.contains(&super::FactKey::StructDefined(qualified)),
        "an eventual struct definition must still trigger reclassification"
    );
}

#[test]
#[should_panic(expected = "modules should be indexed before scoping")]
fn compiler2_world_scope_module_panics_for_unindexed_module() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let module = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Unindexed".into(),
    ]));

    world.scope_module(module, Namespace::default());
}

#[test]
fn compiler2_resolve_spec_resolves_types_shapes_and_constraints_against_the_captured_namespace() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::pull::ProductSessions::default();
    let code = world.submit_code(
        Some("spec.fz".to_string()),
        include_str!("../../fixtures2/00049_resolve_spec.fz").to_string(),
    );
    assert!(
        matches!(
            super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "indexing should resolve"
    );
    assert!(world.demand(Job::ScopeCode(code)), "scoping should be demandable");
    assert!(
        matches!(
            super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "scoping should resolve"
    );

    // resolve_spec reads each referenced type from the TypeDefined store, so pull
    // them first — the production order the contract seam will follow.
    let elem = TypeName {
        module: ModuleId::GLOBAL,
        name: "tkf_elem".to_string(),
        arity: 0,
    };
    let boxed = TypeName {
        module: ModuleId::GLOBAL,
        name: "tkf_box".to_string(),
        arity: 1,
    };
    assert!(world.demand(Job::DeriveTypeDef(elem)));
    assert!(world.demand(Job::DeriveTypeDef(boxed)));
    assert!(
        matches!(
            super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "the referenced types should resolve"
    );

    let function = world.reference_function(ModuleId::GLOBAL, "tkf_f", 2);
    assert!(
        world.demand(Job::DefineFunction(function)),
        "defined function materialization should be demandable when a caller actually needs it",
    );
    // The scope walk published the grouped quoted source; the surface below is
    // what the demand above still has to derive.
    assert!(
        world.function_source(function).is_some(),
        "scoping should publish the grouped quoted function source before define",
    );
    let outcome = super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive();
    assert!(
        matches!(outcome, DriveOutcome::Resolved),
        "demanding the function should derive its function surface on demand",
    );
    let (source, surface) = world.function_definition(function);
    let spec = surface
        .attrs
        .iter()
        .find_map(|attr| match attr {
            Attribute::Spec(spec) => Some(spec.clone()),
            _ => None,
        })
        .expect("tkf_f declares an @spec");
    let resolved = world
        .resolve_spec(source.namespace(), &spec)
        .expect("the spec resolves against the function's captured namespace");

    // Expected hard types, rendered through the same interner for a format-
    // agnostic comparison.
    let mut expect = Types::new();
    let float = expect.float();
    let list_float = expect.list(float);
    let int = expect.int();
    let list_int = expect.list(int);

    assert_eq!(resolved.params.len(), 2, "two declared parameters");
    assert_eq!(
        world.types_mut().display(&resolved.params[0]),
        expect.display(&list_float),
        "tkf_box(float) instantiates the box template to a list of float",
    );
    assert_eq!(
        world.types_mut().display(&resolved.params[1]),
        expect.display(&int),
        "tkf_elem resolves to its integer inner",
    );
    // fz-hwn.27.14 + .27.13: `resolve_spec` addresses the whole spec scope at
    // the binder, so the spec's result variable `x` is the RESULT-SLOT ADDRESS
    // r0 — not an encounter ordinal — and now renders legibly as `r0` rather
    // than a bare `αN`.
    let expect_r0 = expect.result_alpha();
    assert_eq!(
        world.types_mut().display(&resolved.result),
        expect.display(&expect_r0),
        "the result is the result-slot address r0 (the spec's `x`), rendered legibly",
    );
    let r0 = world.types_mut().result_alpha();
    assert_eq!(
        resolved.result, r0,
        "the spec result is addressed to r0 by construction"
    );

    // The `when x: tkf_box(tkf_elem)` bound resolves to list(integer), keyed by
    // the variable the result names — re-keyed onto its address r0 through the
    // resolver's name→address env.
    assert_eq!(resolved.constraints.len(), 1, "one when-clause bound");
    let r0_id = world.types_mut().result_alpha_id();
    let bound = resolved
        .constraints
        .get(&r0_id)
        .copied()
        .expect("x is constrained, keyed by its address r0");
    assert_eq!(
        world.types_mut().display(&bound),
        expect.display(&list_int),
        "tkf_box(tkf_elem) instantiates to a list of integer",
    );
}

#[test]
fn compiler2_define_function_stages_expanded_source_before_definition() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::pull::ProductSessions::default();
    let code = world.submit_code(Some("staged_source.fz".to_string()), "def main(), do: 42\n".to_string());
    assert!(
        matches!(
            super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "indexing should resolve"
    );
    assert!(world.demand(Job::ScopeCode(code)), "scoping should be demandable");
    assert!(
        matches!(
            super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "scoping should resolve"
    );

    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    // The walk published the raw source; keep it so it can be compared against
    // what the later define drive derives.
    let raw = world
        .function_source(main)
        .expect("scoping should publish raw function source")
        .clone();
    assert!(
        world.fact_revision(&FactKey::ExpandedFunctionSource(main)).is_none(),
        "scoping alone should not yet stage expanded function source",
    );

    assert!(
        world.demand(Job::DefineFunction(main)),
        "DefineFunction should be demandable"
    );
    assert!(
        matches!(
            super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
            DriveOutcome::Resolved
        ),
        "demanding the function should stage expanded source and then define it",
    );

    let expanded = world
        .expanded_function_source(main)
        .expect("DefineFunction should first materialize staged expanded source");
    assert_eq!(
        raw.declared_root().unwrap().key(),
        expanded.declared_root().unwrap().key(),
        "before raw publication flips over, staged expanded source should preserve the same quoted root",
    );
    assert!(
        world.function_defined_revision(main).is_some(),
        "the function should end the drive in the defined state",
    );
}

#[test]
fn compiler2_activation_inputs_are_distinct_from_the_canonical_activation_key() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: true,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Ignore])));

    // A recursive fn's UNDEMANDED slot collapses to its convergence class
    // in the KEY (list(int) -> list(any)), while the body-input EVIDENCE
    // keeps the precise type. (Numeric literals no longer exist to widen;
    // the list collapse is the surviving canonicalization.)
    let int = world.types_mut().int();
    let raw_input = world.types_mut().list(int);
    let key = world.activation_key(root, function, &[raw_input]);
    let canonical_input = key
        .type_inputs(world.types())
        .expect("a key no cycle seats states every type")[0];

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![raw_input].into())],
            ..JobEffects::default()
        },
    );

    let observed_inputs = world
        .activation_inputs_joined(&key)
        .expect("publishing activation inputs should materialize a separate body-evidence fact");
    assert_eq!(
        observed_inputs,
        vec![raw_input],
        "activation body evidence should preserve the published caller input",
    );
    assert!(
        !world.types().is_equivalent(&canonical_input, &observed_inputs[0]),
        "recursive key convergence should not overwrite the separate activation-input evidence",
    );
}

#[test]
fn compiler2_an_evidence_row_folds_a_self_nested_closure_the_way_its_key_does() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "reduce", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    // A closure of one lambda nested in the captures of another closure of
    // that lambda: the shape a reducer re-wrapped on every lap takes.
    let lambda = ClosureTarget(3);
    let int = world.types_mut().int();
    let once = world.types_mut().closure_lit(lambda, vec![int], 2);
    let nested = world.types_mut().closure_lit(lambda, vec![once], 2);
    let folded = world.types_mut().fold_self_nested_closures(&nested);
    assert_ne!(folded, nested, "the nesting is something to fold");
    let folded_closure = folded;
    let mut folded = [folded];
    world.types_mut().address_inputs(&mut folded);
    let key = world.activation_key(root, function, &[nested]);
    let folded_key = world.activation_key(root, function, &[folded_closure]);
    assert_eq!(key, folded_key, "the key folds the nesting");

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![nested].into())],
            ..JobEffects::default()
        },
    );

    assert_eq!(
        world
            .activation_inputs_joined(&key)
            .expect("the contribution is stored"),
        folded,
        "the evidence row stored under a key folds the nesting exactly as the key does",
    );
}

#[test]
fn compiler2_recursive_activation_key_ignores_accumulator_list_shape() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "partition", 4);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: true,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(
        function,
        unforwarded_demand(vec![
            DispatchDemand::Whole,
            DispatchDemand::ListShape(Box::new(DispatchDemand::Whole)),
            DispatchDemand::Ignore,
            DispatchDemand::Ignore,
        ]),
    ));

    let int = world.types_mut().int();
    let list_int = world.types_mut().list(int);
    let empty = world.types_mut().empty_list();
    let non_empty = world.types_mut().non_empty_list(int);

    let initial = world.activation_key(root, function, &[int, non_empty, empty, empty]);
    let lo_accumulated = world.activation_key(root, function, &[int, list_int, non_empty, empty]);
    let hi_accumulated = world.activation_key(root, function, &[int, list_int, empty, non_empty]);

    assert_eq!(
        initial, lo_accumulated,
        "ignored accumulator list shape must not split recursive activation keys",
    );
    assert_eq!(
        initial, hi_accumulated,
        "ignored accumulator list shape must not split recursive activation keys",
    );
}

#[test]
fn compiler2_recursive_activation_key_ignores_tuple_accumulator_list_shape() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "split_while_cont", 3);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: true,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(
        function,
        unforwarded_demand(vec![
            DispatchDemand::ListShape(Box::new(DispatchDemand::Ignore)),
            DispatchDemand::Ignore,
            DispatchDemand::Ignore,
        ]),
    ));

    let int = world.types_mut().int();
    let list_int = world.types_mut().list(int);
    let empty = world.types_mut().empty_list();
    let non_empty = world.types_mut().non_empty_list(int);
    let initial_acc = world.types_mut().tuple(&[empty, empty]);
    let left_accumulated = world.types_mut().tuple(&[non_empty, empty]);
    let right_accumulated = world.types_mut().tuple(&[empty, non_empty]);
    let callable_a = {
        let result = world.types_mut().atom_lit("cont");
        world.types_mut().arrow(&[int], result)
    };
    let callable_b = {
        let result = world.types_mut().atom_lit("halt");
        world.types_mut().arrow(&[int], result)
    };

    let initial = world.activation_key(root, function, &[list_int, initial_acc, callable_a]);
    let left = world.activation_key(root, function, &[list_int, left_accumulated, callable_a]);
    let right = world.activation_key(root, function, &[list_int, right_accumulated, callable_b]);

    assert_eq!(
        initial, left,
        "ignored tuple accumulator list shape must not split recursive activation keys",
    );
    assert_eq!(
        initial, right,
        "ignored callable surface details must not split recursive activation keys",
    );
}

#[test]
fn whole_input_evidence_keeps_wrapped_cells_and_forgets_unobserved_summary_heads() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".into(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "forward_frame", 1);
    world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: false,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        },
    );
    world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole]));
    let types = world.types_mut();
    let empty = types.empty_list();
    let int = types.int();
    let marker = types.atom_lit("marker");
    let tail = types.list(int);
    let payload = types.cons_cell(int, empty);
    let frame = types.cons_cell(marker, payload);
    let summary = types.cons(marker, tail);
    let forgotten = types.forget_list_heads(&summary);
    assert_ne!(summary, forgotten);
    let offered = types.tuple(&[frame, summary]);
    let expected = types.tuple(&[frame, forgotten]);
    let key = world.activation_key(root, function, &[offered]);
    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![offered].into())],
            ..JobEffects::default()
        },
    );
    assert_eq!(world.activation_inputs_joined(&key), Some(&[expected][..]));
}

#[test]
fn compiler2_activation_input_join_is_quiet_for_absorbed_list_evidence() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "subtract", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    let int = world.types_mut().int();
    let empty = world.types_mut().empty_list();
    let list_int = world.types_mut().list(int);
    let non_empty_int = world.types_mut().non_empty_list(int);
    let empty_then_list = world.types_mut().union(empty, list_int);
    let list_then_empty = world.types_mut().union(list_int, empty);
    let non_empty_then_list = world.types_mut().union(non_empty_int, list_int);
    assert_eq!(empty_then_list, list_int);
    assert_eq!(list_then_empty, list_int);
    assert_eq!(non_empty_then_list, list_int);

    let key = world.activation_key(root, function, &[list_int]);
    assert_eq!(world.activation_key(root, function, &[empty_then_list]), key);
    assert_eq!(world.activation_key(root, function, &[list_then_empty]), key);
    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![list_int].into())],
            ..JobEffects::default()
        },
    );

    assert_eq!(
        world.activation_inputs_joined(&key),
        Some(&[list_int][..]),
        "absorbed list evidence must retain the existing interned allocation",
    );
    let revision = world
        .fact_revision(&FactKey::ActivationInputs(key.clone()))
        .expect("activation-input fact should exist after the first contribution");
    let fact = FactKey::ActivationInputs(key.clone());
    let dependency = DependencyKey::Fact(fact.clone());
    let reader = Job::DeriveExecutableFacts(super::ExecutableKey {
        activation: key.clone(),
        need: super::ExecutableNeed::Value,
    });
    world.complete_job(
        reader.clone(),
        JobEffects {
            reads: vec![FactUse::current(fact)],
            ..JobEffects::default()
        },
    );
    let pending_before = world.work_graph.pending_jobs();

    let step = world.complete_job(
        Job::AnalyzeActivation(key.clone()),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![empty_then_list].into())],
            ..JobEffects::default()
        },
    );
    assert_eq!(
        world.fact_revision(&FactKey::ActivationInputs(key)),
        Some(revision),
        "the same interned contribution must not advance the activation-input revision",
    );
    assert!(
        step.changed.iter().all(|change| change.key != dependency),
        "the same interned contribution must not requeue semantic work",
    );
    assert!(
        !step.wakes.iter().any(|wake| wake.job == reader),
        "equal reproduction must not wake the subscribed reader: {:?}",
        step.wakes,
    );
    assert_eq!(
        world.work_graph.pending_jobs(),
        pending_before,
        "equal reproduction must add no agenda work",
    );
}

#[test]
fn compiler2_activation_analysis_preserves_prior_input_frontier() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let caller = world.reference_function(ModuleId::GLOBAL, "caller", 1);
    let callee = world.reference_function(ModuleId::GLOBAL, "callee", 1);
    assert!(world.define_body_keying(
        caller,
        BodyKeying {
            recursive: true,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(caller, unforwarded_demand(vec![DispatchDemand::Whole])));
    assert!(world.define_body_keying(
        callee,
        BodyKeying {
            recursive: true,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(callee, unforwarded_demand(vec![DispatchDemand::Whole])));

    let int = world.types_mut().int();
    let caller_key = world.activation_key(root, caller, &[int]);
    let callee_key = world.activation_key(root, callee, &[int]);

    world.complete_job(
        Job::AnalyzeActivation(caller_key.clone()),
        JobEffects {
            activation_input_contributions: vec![(callee_key.clone(), vec![int].into())],
            ..JobEffects::default()
        },
    );
    let revision = world
        .fact_revision(&FactKey::ActivationInputs(callee_key.clone()))
        .expect("callee input evidence should be published");

    let step = world.complete_job(
        Job::AnalyzeActivation(caller_key),
        JobEffects {
            activation_input_contributions: vec![],
            ..JobEffects::default()
        },
    );

    assert_eq!(
        world.activation_inputs_joined(&callee_key),
        Some(&[int][..]),
        "semantic analysis should not retract prior activation-input evidence when a callsite temporarily disappears",
    );
    assert_eq!(
        world.fact_revision(&FactKey::ActivationInputs(callee_key.clone())),
        Some(revision),
        "preserving the semantic frontier should avoid a withdrawal revision",
    );
    assert!(
        step.changed
            .iter()
            .all(|change| change.key != DependencyKey::Fact(FactKey::ActivationInputs(callee_key.clone()))),
        "preserving the semantic frontier should not requeue activation analysis",
    );
}

#[test]
fn compiler2_recursive_list_shape_key_accepts_joined_list_family_evidence() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "delete_first", 2);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: true,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(
        function,
        unforwarded_demand(vec![
            DispatchDemand::ListShape(Box::new(DispatchDemand::Whole)),
            DispatchDemand::Ignore,
        ]),
    ));

    let int = world.types_mut().int();
    let list_int = world.types_mut().list(int);
    let non_empty_int = world.types_mut().non_empty_list(int);
    let joined_list_family = world.types_mut().union(list_int, non_empty_int);

    let direct = world.activation_key(root, function, &[list_int, int]);
    let joined = world.activation_key(root, function, &[joined_list_family, int]);
    assert_eq!(
        direct, joined,
        "recursive list-shape keys should not split when upstream evidence is an equivalent joined list family",
    );
}

/// A publisher that sends an input its entry already holds changes nothing, so
/// no key has its contributors folded again. A publisher that widens its entry
/// does, once per key. Read off the completion, which is what telemetry renders.
#[test]
fn a_repeated_activation_input_contribution_refolds_nothing() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    let input_a = world.types_mut().atom_lit("a");
    let input_b = world.types_mut().atom_lit("b");
    let input_c = world.types_mut().atom_lit("c");
    let key = world.activation_key(root, function, &[input_a]);
    let contribute = |world: &mut World, job: Job, input| {
        world
            .complete_job(
                job,
                JobEffects {
                    activation_input_contributions: vec![(key.clone(), vec![input].into())],
                    ..JobEffects::default()
                },
            )
            .activation_input_refolds
    };

    let analysis = Job::AnalyzeActivation(key.clone());
    assert_eq!(
        contribute(&mut world, Job::SeedRoot(root), input_a),
        1,
        "a new key folds once"
    );
    assert_eq!(
        contribute(&mut world, analysis.clone(), input_b),
        1,
        "a new contributor folds once"
    );
    assert_eq!(
        contribute(&mut world, analysis.clone(), input_b),
        0,
        "an input the publisher's entry already holds refolds nothing",
    );
    assert_eq!(
        contribute(&mut world, analysis, input_c),
        1,
        "a widened entry folds the key's contributors again",
    );
}

#[test]
fn compiler2_activation_inputs_retract_one_publishers_stale_contribution() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    let input_a = world.types_mut().atom_lit("a");
    let input_b = world.types_mut().atom_lit("b");
    let key = world.activation_key(root, function, &[input_a]);

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![input_a].into())],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::AnalyzeActivation(key.clone()),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![input_b].into())],
            ..JobEffects::default()
        },
    );

    let fact = FactKey::ActivationInputs(key.clone());
    let dependency = DependencyKey::Fact(fact.clone());
    let reader = Job::LowerFunction(function);
    world.complete_job(
        reader.clone(),
        JobEffects {
            reads: vec![FactUse::current(fact)],
            ..JobEffects::default()
        },
    );
    while world.work_graph.pop().map(|(job, _)| job).is_some() {}

    let step = world.complete_job(Job::SeedRoot(root), JobEffects::default());
    assert!(
        step.changed.iter().any(|change| {
            change.key == DependencyKey::Fact(FactKey::ActivationInputs(key.clone()))
                && change.old_revision.is_some()
                && change.new_revision.is_some()
                && change.new_revision > change.old_revision
        }),
        "retracting one publisher should republish the still-present activation-input fact when the joined body evidence changes",
    );
    assert_eq!(
        world.activation_inputs_joined(&key),
        Some(&[input_b][..]),
        "the surviving publisher's input should remain as the body evidence after the stale contribution retracts",
    );
    let wakes = step
        .wakes
        .iter()
        .filter(|wake| wake.job == reader && wake.cause == FactUse::current(dependency.clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        wakes.len(),
        1,
        "the narrowed aggregate should wake its exact reader once"
    );
    assert!(
        wakes[0].shift,
        "the authoritative contribution withdrawal must reach the reader as a ground shift",
    );
    assert!(
        world.work_graph.rebased(&reader),
        "the reader must replace evidence derived from the removed input row",
    );
}

#[test]
fn a_fresh_recursive_input_cannot_support_itself_after_its_seed_withdraws() {
    for surviving_seed in [None, Some("live"), Some("withdrawing")] {
        let mut world = World::new();
        let root = world.submit_root(None, "main".into(), 0, super::ExecutableNeed::Value);
        let recursive = world.reference_function(ModuleId::GLOBAL, "recursive", 1);
        let retiring = world.reference_function(ModuleId::GLOBAL, "retiring", 0);
        let surviving = world.reference_function(ModuleId::GLOBAL, "surviving", 0);
        world.define_static_reach(recursive, Rc::new([recursive].into_iter().collect()));
        let withdrawn = world.types_mut().atom_lit("withdrawing");
        let echo = world.types_mut().atom_lit("echo");
        world.define_body_keying(
            recursive,
            BodyKeying {
                cycle_inputs_bounded: false,
                recursive: true,
                consumes_callable_identity: false,
                cycle_supplied: crate::compiler2::ParamSet::default(),
            },
        );
        world.define_input_demand(recursive, unforwarded_demand(vec![DispatchDemand::Ignore]));
        let key = world.activation_key(root, recursive, &[withdrawn]);
        let retiring = Job::AnalyzeActivation(world.activation_key(root, retiring, &[]));
        let recursive = Job::AnalyzeActivation(key.clone());
        let publish = |world: &mut World, publisher, input| {
            world.complete_job(
                publisher,
                JobEffects {
                    outputs: vec![FactKey::Activation(key.clone())],
                    activation_input_contributions: vec![(key.clone(), vec![input].into())],
                    ..JobEffects::default()
                },
            );
        };
        publish(&mut world, retiring.clone(), withdrawn);
        let surviving = surviving_seed.map(|name| {
            let input = world.types_mut().atom_lit(name);
            let job = Job::AnalyzeActivation(world.activation_key(root, surviving, &[]));
            publish(&mut world, job, input);
            input
        });
        publish(&mut world, recursive, echo);
        super::drive::ExecutionContext::new(&mut world, &NullTelemetry)
            .define_activation_return(&key, super::semantic::PathResult::Value(echo));
        assert_eq!(
            world.activation_input_alternatives(&key).unwrap().rows().len(),
            2 + usize::from(surviving_seed == Some("live")),
        );

        world.complete_job(
            retiring,
            JobEffects {
                retired: true,
                withdrawn_activations: vec![key.clone()],
                ..JobEffects::default()
            },
        );

        assert_eq!(
            world.activation_return_evidence(&key),
            Some(super::semantic::PathResult::Value(echo)),
            "a fresh withdrawal preserves the published return during re-analysis",
        );
        if surviving == Some(withdrawn) {
            assert_eq!(
                world.activation_input_alternatives(&key).unwrap().rows().len(),
                2,
                "an equal seed keeps the recursive evidence grounded",
            );
        } else {
            let expected = surviving.into_iter().collect::<Vec<_>>();
            assert_eq!(
                world.activation_inputs_joined(&key).unwrap_or_default(),
                expected,
                "only external seeds can ground a new recursive walk",
            );
        }
    }
}

#[test]
fn an_overlapping_fresh_restart_does_not_hide_a_retained_return_reset() {
    use super::identity::ActivationKey;
    use fz_engine::SemanticOrd;

    let mut world = World::new();
    let root = world.submit_root(None, "main".into(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "recursive", 1);
    let publisher = world.reference_function(ModuleId::GLOBAL, "retiring", 0);
    world.define_static_reach(function, Rc::new([function].into_iter().collect()));

    let a = world.types_mut().atom_lit("a");
    let b = world.types_mut().atom_lit("b");
    let first = ActivationKey::from_inputs(root, function, &[a], world.types_mut());
    let second = ActivationKey::from_inputs(root, function, &[b], world.types_mut());
    let (fresh, retained, fresh_seed, retained_seed) = if first.semantic_cmp(&second, world.types()).is_lt() {
        (first, second, a, b)
    } else {
        (second, first, b, a)
    };
    let echo = world.types_mut().atom_lit("echo");
    super::drive::ExecutionContext::new(&mut world, &NullTelemetry)
        .define_activation_return(&retained, super::semantic::PathResult::Value(echo));
    world.complete_job(
        Job::AnalyzeActivation(retained.clone()),
        JobEffects {
            outputs: vec![FactKey::ReturnType(retained.clone())],
            ..JobEffects::default()
        },
    );
    world.submit_code(Some("additional.fz".into()), "def additional(), do: 1".into());
    super::drive::ExecutionContext::new(&mut world, &NullTelemetry)
        .define_activation_return(&fresh, super::semantic::PathResult::Value(echo));

    let publisher = Job::AnalyzeActivation(world.activation_key(root, publisher, &[]));
    world.complete_job(
        publisher.clone(),
        JobEffects {
            activation_input_contributions: vec![
                (fresh.clone(), vec![fresh_seed].into()),
                (retained.clone(), vec![retained_seed].into()),
            ],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::AnalyzeActivation(fresh.clone()),
        JobEffects {
            outputs: vec![FactKey::ReturnType(fresh.clone())],
            activation_input_contributions: vec![(retained.clone(), vec![echo].into())],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        publisher,
        JobEffects {
            retired: true,
            withdrawn_activations: vec![fresh.clone(), retained.clone()],
            ..JobEffects::default()
        },
    );

    assert_eq!(
        world.activation_return_evidence(&fresh),
        Some(super::semantic::PathResult::Value(echo))
    );
    assert_eq!(
        world.activation_return_evidence(&retained),
        None,
        "the retained restart must clear its return even when a fresh one could visit it first",
    );
}

/// fz-9i4.7.10.2: two correlated publications stay two whole rows. No row is
/// ever synthesized by pairing one publication's column with another's — the
/// Cartesian combination the pointwise join used to invent.
#[test]
fn compiler2_correlated_activation_input_rows_stay_alternatives() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 2);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(
        function,
        unforwarded_demand(vec![DispatchDemand::Whole, DispatchDemand::Whole])
    ));

    let int = world.types_mut().int();
    let atom = world.types_mut().atom();
    let int_list = world.types_mut().list(int);
    let atom_list = world.types_mut().list(atom);
    let key = world.activation_key(root, function, &[int_list, int]);

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![
                (key.clone(), vec![int_list, int].into()),
                (key.clone(), vec![atom_list, atom].into()),
            ],
            ..JobEffects::default()
        },
    );

    let alternatives = world
        .activation_input_alternatives(&key)
        .expect("correlated contributions should publish alternatives")
        .clone();
    let rows = alternatives
        .rows()
        .iter()
        .map(|row| row.columns().to_vec())
        .collect::<Vec<_>>();
    assert_eq!(
        rows.len(),
        2,
        "each correlated publication should survive as its own row"
    );
    assert!(rows.contains(&vec![int_list, int]), "the int row should survive whole");
    assert!(
        rows.contains(&vec![atom_list, atom]),
        "the atom row should survive whole"
    );
    assert!(
        !rows.contains(&vec![int_list, atom]) && !rows.contains(&vec![atom_list, int]),
        "no cross-product row may be synthesized from mixed columns",
    );

    let joined = world
        .activation_inputs_joined(&key)
        .expect("the joined projection should exist alongside the rows")
        .to_vec();
    let expected_joined = vec![
        world.types_mut().union(atom_list, int_list),
        world.types_mut().union(atom, int),
    ];
    let equivalent = joined
        .iter()
        .zip(&expected_joined)
        .all(|(left, right)| world.types().is_equivalent(left, right));
    assert!(
        equivalent,
        "the joined projection should be the column-wise union across rows",
    );
}

/// fz-9i4.7.10.2: dropping one publisher's contribution retracts its rows and
/// only its rows; the surviving publisher's correlation stands untouched.
#[test]
fn compiler2_withdrawing_a_publisher_retracts_only_its_rows() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    let input_a = world.types_mut().atom_lit("a");
    let input_b = world.types_mut().atom_lit("b");
    let key = world.activation_key(root, function, &[input_a]);

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![input_a].into())],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::AnalyzeActivation(key.clone()),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![input_b].into())],
            ..JobEffects::default()
        },
    );
    assert_eq!(
        world.activation_input_alternatives(&key).map(|alts| alts.rows().len()),
        Some(2),
        "distinct publisher rows should coexist as alternatives",
    );

    world.complete_job(Job::SeedRoot(root), JobEffects::default());
    let rows = world
        .activation_input_alternatives(&key)
        .expect("the surviving publisher's fact should remain")
        .rows()
        .iter()
        .map(|row| row.columns().to_vec())
        .collect::<Vec<_>>();
    assert_eq!(
        rows,
        vec![vec![input_b]],
        "withdrawing one publisher should retract exactly its row",
    );
}

/// The alternatives antichain is finite by construction — past
/// `ACTIVATION_INPUT_ROW_BUDGET` rows it widens to its single column-wise
/// joined row.
#[test]
fn compiler2_activation_input_rows_widen_past_the_budget() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    let inputs = (0..=super::semantic::ACTIVATION_INPUT_ROW_BUDGET)
        .map(|index| world.types_mut().atom_lit(&format!("row_{index}")))
        .collect::<Vec<_>>();
    let key = world.activation_key(root, function, &[inputs[0]]);

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: inputs.iter().map(|input| (key.clone(), vec![*input].into())).collect(),
            ..JobEffects::default()
        },
    );

    let alternatives = world
        .activation_input_alternatives(&key)
        .expect("budget-overflowing contributions should still publish")
        .clone();
    assert_eq!(
        alternatives.rows().len(),
        1,
        "past the row budget the antichain should widen to one joined row",
    );
    assert_eq!(
        alternatives.rows()[0].columns(),
        alternatives.joined(),
        "the widened row should be the joined projection itself",
    );
}

#[test]
fn compiler2_waiting_job_keeps_activation_input_contributions() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let function = world.reference_function(ModuleId::GLOBAL, "loop", 1);
    assert!(world.define_body_keying(
        function,
        BodyKeying {
            recursive: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
            cycle_inputs_bounded: false,
        }
    ));
    assert!(world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole])));

    let input = world.types_mut().int_lit(1);
    let key = world.activation_key(root, function, &[input]);

    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            activation_input_contributions: vec![(key.clone(), vec![input].into())],
            ..JobEffects::default()
        },
    );
    assert!(world.activation_inputs_joined(&key).is_some());

    // A blocked re-run of the same publisher lists no contributions. Pausing
    // must not withdraw the standing body evidence.
    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            waits: vec![FactUse::current(FactKey::FunctionDefined(function))],
            ..JobEffects::default()
        },
    );
    assert_eq!(
        world.activation_inputs_joined(&key),
        Some(&[input][..]),
        "a waiting completion must not withdraw the publisher's standing contributions",
    );
}

#[test]
fn terminal_unresolved_inventory_uses_semantic_order_across_type_mint_histories() {
    let inventory = |non_empty_first: bool| {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let root = super::RootId::for_test(0);
        let function = world.reference_function(ModuleId::GLOBAL, "lists", 1);
        let int = world.types_mut().int();
        let (list, non_empty, list_activation, non_empty_activation) = if non_empty_first {
            let non_empty = world.types_mut().non_empty_list(int);
            let non_empty_activation =
                super::ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            let list = world.types_mut().list(int);
            let list_activation = super::ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            (list, non_empty, list_activation, non_empty_activation)
        } else {
            let list = world.types_mut().list(int);
            let list_activation = super::ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            let non_empty = world.types_mut().non_empty_list(int);
            let non_empty_activation =
                super::ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            (list, non_empty, list_activation, non_empty_activation)
        };
        assert_ne!(list, non_empty);
        let raw_order = list_activation.arrow < non_empty_activation.arrow;
        let list_fact = FactKey::Executable(super::ExecutableKey {
            activation: list_activation,
            need: super::ExecutableNeed::Value,
        });
        let non_empty_fact = FactKey::Executable(super::ExecutableKey {
            activation: non_empty_activation,
            need: super::ExecutableNeed::Value,
        });
        let registrations = if non_empty_first {
            vec![
                FactUse::settled(non_empty_fact.clone()),
                FactUse::settled(list_fact.clone()),
            ]
        } else {
            vec![
                FactUse::settled(list_fact.clone()),
                FactUse::settled(non_empty_fact.clone()),
            ]
        };
        let completion = world.complete_job(
            Job::DefineFunction(function),
            JobEffects {
                waits: registrations,
                ..JobEffects::default()
            },
        );
        let classify = |wait: &FactUse<DependencyKey>| {
            if wait.fact() == &DependencyKey::Fact(list_fact.clone()) {
                "list"
            } else if wait.fact() == &DependencyKey::Fact(non_empty_fact.clone()) {
                "non_empty_list"
            } else {
                panic!("unexpected unresolved fact: {wait:?}")
            }
        };
        let completion_order = completion.blocked.iter().map(classify).collect::<Vec<_>>();

        let DriveOutcome::Unresolved { waits } = super::drive::ExecutionContext::new(&mut world, &tel).drive() else {
            panic!("unmapped executable facts must remain terminally unresolved");
        };
        let order = waits.iter().map(|wait| classify(&wait.fact)).collect::<Vec<_>>();
        (raw_order, completion_order, order)
    };

    let list_first = inventory(false);
    let non_empty_first = inventory(true);
    assert_ne!(
        list_first.0, non_empty_first.0,
        "the fixture must reverse raw activation-arrow order"
    );
    assert_eq!(
        (list_first.1, list_first.2),
        (non_empty_first.1, non_empty_first.2),
        "completion effects and terminal diagnostics must use canonical semantic fact order"
    );
}

#[test]
fn completion_outputs_movements_and_wakes_use_semantic_order_across_seeds() {
    let completion_order = |non_empty_first: bool| {
        let mut world = World::new();
        let root = super::RootId::for_test(0);
        let function = world.reference_function(ModuleId::GLOBAL, "lists", 1);
        let int = world.types_mut().int();
        let (list_key, non_empty_key) = if non_empty_first {
            let non_empty = world.types_mut().non_empty_list(int);
            let non_empty_key = super::ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            let list = world.types_mut().list(int);
            let list_key = super::ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            (list_key, non_empty_key)
        } else {
            let list = world.types_mut().list(int);
            let list_key = super::ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            let non_empty = world.types_mut().non_empty_list(int);
            let non_empty_key = super::ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            (list_key, non_empty_key)
        };
        let raw_order = list_key.arrow < non_empty_key.arrow;
        let list_fact = FactKey::ReturnType(list_key);
        let non_empty_fact = FactKey::ReturnType(non_empty_key);
        world.complete_job(
            Job::SeedRoot(root),
            JobEffects {
                waits: vec![
                    FactUse::current(list_fact.clone()),
                    FactUse::current(non_empty_fact.clone()),
                ],
                ..JobEffects::default()
            },
        );
        let mut outputs = vec![list_fact.clone(), non_empty_fact.clone()];
        if non_empty_first {
            outputs.reverse();
        }
        let completion = world.complete_job(
            Job::DeriveRecursive(function),
            JobEffects {
                changed: outputs.clone(),
                outputs,
                ..JobEffects::default()
            },
        );
        let classify = |fact: &DependencyKey| {
            if fact == &DependencyKey::Fact(list_fact.clone()) {
                "list"
            } else if fact == &DependencyKey::Fact(non_empty_fact.clone()) {
                "non_empty_list"
            } else {
                panic!("unexpected completion fact: {fact:?}")
            }
        };
        let changed = completion
            .changed
            .iter()
            .map(|change| classify(&change.key))
            .collect::<Vec<_>>();
        let movements = completion
            .movements
            .iter()
            .map(|movement| classify(&movement.key))
            .collect::<Vec<_>>();
        let wakes = completion
            .wakes
            .iter()
            .map(|wake| classify(wake.cause.fact()))
            .collect::<Vec<_>>();
        (raw_order, changed, movements, wakes)
    };

    let list_first = completion_order(false);
    let non_empty_first = completion_order(true);
    assert_ne!(list_first.0, non_empty_first.0, "the fixture must reverse raw Ty order");
    assert_eq!(
        (&list_first.1, &list_first.2, &list_first.3),
        (&non_empty_first.1, &non_empty_first.2, &non_empty_first.3),
        "one typed order must own output application, movements, and wake publication"
    );
}

/// The other half of the arm above (fz-kdt.69.1): a callee's `Activation` is
/// its CALLER's claim, and `Job::SeedActivation` is not its producer.
///
/// When the caller's ground shifts and its re-derivation no longer reaches the
/// callee, that withdrawal is knowledge. Answering the now-orphaned key with a
/// seed — rows reconstructed from the key's own arrow — would resurrect exactly
/// what the caller just let go, and no retraction could ever stick.
#[test]
fn a_withdrawn_caller_discovered_activation_is_never_reseeded() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::pull::ProductSessions::default();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    // `submit_root` demands `RootEntry` through the same gate-checked path
    // every other job uses (fz-afu.2): a submitted root now carries a
    // standing demand (`drive::demand_root_frontier_seeds`) that keeps
    // re-poking `SeedRoot`'s gate chain on every later stall until it has
    // actually run, the same way `activation_frontier` does for a published
    // activation -- so `main/0` can no longer be starved by discarding its
    // seed job once. Defining it here, alongside the callee/caller pair,
    // lets it settle for real through the ordinary pipeline instead of being
    // artificially suppressed; the rest of this test only uses `root` as an
    // identity namespace for the activation keys it fabricates below.
    world.submit_code(Some("main.fz".to_string()), "def main(), do: 0\n".to_string());
    world.submit_code(
        Some("callee.fz".to_string()),
        "def echoval(a), do: a\n\ndef ask(a), do: echoval(a)\n".to_string(),
    );
    let echoval = world.reference_function(ModuleId::GLOBAL, "echoval", 1);
    let ask = world.reference_function(ModuleId::GLOBAL, "ask", 1);
    for function in [echoval, ask] {
        world.demand(Job::DefineFunction(function));
        world.demand(Job::LowerFunction(function));
        world.demand(Job::PlanEntryDispatch(function));
        world.demand(Job::DeriveRecursive(function));
        world.demand(Job::DeriveInputDemand(function));
    }
    assert_eq!(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved,
        "both bodies' own facts should settle before the producer-map setup",
    );
    let input = world.types_mut().atom_lit("a");
    let caller = world.activation_key(root, ask, &[input]);
    let callee = world.activation_key(root, echoval, &[input]);

    // The caller's analysis stands on a ground fact and claims the callee it
    // reached — `Activation`, `ActivationInputs`, and the input evidence.
    let ground = TypeName {
        module: ModuleId::GLOBAL,
        name: "Ground".to_string(),
        arity: 0,
    };
    world.complete_job(
        Job::DeriveTypeDef(ground.clone()),
        JobEffects {
            outputs: vec![FactKey::TypeDefined(ground.clone())],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::AnalyzeActivation(caller.clone()),
        JobEffects {
            reads: vec![FactUse::current(FactKey::TypeDefined(ground.clone()))],
            outputs: vec![
                FactKey::Activation(callee.clone()),
                FactKey::ActivationInputs(callee.clone()),
            ],
            activation_input_contributions: vec![(callee.clone(), vec![input].into())],
            ..JobEffects::default()
        },
    );
    assert!(
        world.has_fact(&FactKey::Activation(callee.clone())),
        "the caller's analysis is the callee activation's publisher",
    );

    // Publishing the claim already demanded the callee's own first analysis,
    // the instant it was recorded (`World::demand_recorded_needs`). Pop it
    // out now, without running it yet, to hold it exactly where a real drive
    // would have found it pending -- so the ground shift below can retract
    // the claim out from under it before it ever gets to run.
    let callee_analysis = world.work_graph.pop().map(|(job, _)| job);
    assert_eq!(
        callee_analysis,
        Some(Job::AnalyzeActivation(callee.clone())),
        "publishing the callee's claim must demand its first analysis immediately",
    );
    let callee_analysis = callee_analysis.unwrap();

    // The ground shifts. The caller rebases, re-derives, and no longer reaches
    // the callee, so its claim on the key is withdrawn.
    world.complete_job(Job::DeriveTypeDef(ground), JobEffects::default());
    assert_eq!(
        world.work_graph.pop().map(|(job, _)| job),
        Some(Job::AnalyzeActivation(caller.clone())),
        "retracting the read fact rebases the caller and re-enqueues it",
    );
    world.complete_job(Job::AnalyzeActivation(caller), JobEffects::default());
    assert!(
        !world.has_fact(&FactKey::Activation(callee.clone())),
        "a rebased conclusion that omits the callee withdraws the caller's claim",
    );

    // Now let the stale, already-demanded callee analysis actually run, for
    // real, against the withdrawn key: it must not resurrect the caller's
    // claim or start any downstream work of its own.
    let effects = super::jobs::run(
        &mut super::drive::ExecutionContext::new(&mut world, &tel),
        &callee_analysis,
    )
    .expect("echoval/1's own analysis has a real, fully-lowered body to conclude against");
    world.complete_job(callee_analysis, effects);
    assert!(
        !world.has_fact(&FactKey::Activation(callee.clone())),
        "a callee's own analysis never republishes the caller's withdrawn claim on it",
    );
    assert_eq!(
        world.work_graph.pending_jobs(),
        0,
        "a withdrawn key's own stale analysis must start no further downstream work",
    );

    assert_eq!(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved,
        "the orphaned key must not stall the drive",
    );
    assert!(
        !world.work_graph.has_run(&Job::SeedActivation(callee.clone())),
        "SeedActivation is not a caller-discovered activation's producer",
    );
    assert!(
        !world.has_fact(&FactKey::Activation(callee)),
        "the withdrawn activation stays absent",
    );
}

/// A blocked fact with no fact->producer arm is the genuine stall: the drive
/// must report it unresolved, never spin the demand-on-stall pass on it.
#[test]
fn compiler2_drive_reports_unmapped_blocked_facts_as_unresolved() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let function = world.reference_function(ModuleId::GLOBAL, "main", 0);
    world.complete_job(
        Job::DeriveRecursive(function),
        JobEffects {
            waits: vec![FactUse::current(FactKey::GuardDispatch(function))],
            ..JobEffects::default()
        },
    );

    let DriveOutcome::Unresolved { waits } = super::drive::ExecutionContext::new(&mut world, &tel).drive() else {
        panic!("a blocked fact with no mapped producer must surface as the genuine stall");
    };
    assert!(
        waits
            .iter()
            .any(|wait| *wait.fact.fact() == DependencyKey::Fact(FactKey::GuardDispatch(function))),
        "the unresolved report should carry the unmapped blocked fact: {waits:?}",
    );
}

/// A protocol callsite whose first pass finds no matching `defimpl` must hold
/// a live subscription on `ProtocolImplProviders(protocol)`, so a `defimpl`
/// discovered in a later-submitted source unit re-wakes and resolves the
/// callsite through the graph's own wake, with no stall-pass poke involved
/// (the drive between the two submissions never has anything blocked to
/// stall on).
#[test]
fn compiler2_protocol_impl_discovered_after_first_pass_rewakes_the_callsite() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::pull::ProductSessions::default();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    world.submit_code(
        Some("protocol.fz".to_string()),
        "defprotocol Integerish do\n  def id(value)\nend\n\ndef main(), do: Integerish.id(41)\n".to_string(),
    );
    assert_eq!(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved,
        "the protocol and its callsite should settle even with zero impls indexed",
    );

    let function = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let main_key = world.activation_key(root, function, &[]);
    assert!(
        matches!(
            world.activation_return(&main_key),
            Some(super::semantic::PathResult::NeverReturns(_))
        ),
        "no `defimpl` exists yet: main's call to Integerish.id cannot resolve a return type",
    );

    // The provider shows up in a later, separately-submitted source unit —
    // exactly how a real program's impls arrive relative to their protocol's
    // callers (a different file, indexed and scoped after the caller).
    world.submit_code(
        Some("impl.fz".to_string()),
        "defimpl Integerish, for: Integer do\n  def id(value), do: value + 1\nend\n".to_string(),
    );
    assert_eq!(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved,
        "indexing the later-discovered impl should settle without stalling",
    );

    assert!(
        matches!(
            world.activation_return(&main_key),
            Some(super::semantic::PathResult::Value(_))
        ),
        "the callsite's standing subscription on ProtocolImplProviders(Integerish) should have re-woken \
         main's analysis once the `defimpl` was discovered, resolving its return type",
    );
}

/// A scope walk publishes the source of every function it scopes. The source
/// fact is that walk's own conclusion, so it stands the moment the scope is
/// walked, with nothing else demanded and no separate job to copy it.
#[test]
fn compiler2_scoping_publishes_each_function_source_it_walks() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let owner = world.submit_code(
        Some("two_functions.fz".to_string()),
        "def first(), do: 1\ndef second(), do: 2\n".to_string(),
    );
    assert!(world.demand(Job::ScopeCode(owner)), "code scoping should be demandable");
    super::drive_harness::assert_resolved(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        "scoping two top-level functions should settle",
    );

    for name in ["first", "second"] {
        let function = world.reference_function(ModuleId::GLOBAL, name, 0);
        assert!(
            world.has_fact(&FactKey::FunctionSource(function)),
            "the walk that scoped `{name}/0` should have published its source fact"
        );
    }
}

/// `demand_function_scope`'s global-module branch must never return empty
/// while a candidate home code is still `Pending` — that emptiness leaves a
/// consumer of the function's source waiting on `FunctionSource` itself, which
/// nothing is yet producing. This exercises all three shapes: unresolved
/// candidate (names `CodeIndexed`, an arm-covered fact that pulls indexing),
/// found home (names `CodeScoped`), and the genuinely terminal case (every
/// code indexed, none is the home).
#[test]
fn compiler2_demand_function_scope_never_empties_on_a_pending_global_home() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::pull::ProductSessions::default();
    let source_owner = world.submit_code(
        Some("global_fn.fz".to_string()),
        "def greet(name), do: name\n".to_string(),
    );
    let function = world.reference_function(ModuleId::GLOBAL, "greet", 1);

    // Before the first drive, the code is still `Pending`: the home is
    // unresolved, so the wait must name an arm-covered fact that pulls
    // indexing forward, not go empty.
    let waits = world
        .demand_function_scope(function)
        .expect("no duplicate global home in this test");
    assert!(
        !waits.is_empty(),
        "a pending candidate home must never leave demand_function_scope empty"
    );
    assert!(
        waits.contains(&FactKey::CodeIndexed(source_owner)),
        "the pending code should be named as a CodeIndexed candidate, got {waits:?}"
    );

    super::drive_harness::assert_resolved(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        "indexing the sole code unit should settle",
    );

    // Now that the code is indexed and it is the function's home, the wait
    // narrows to the found home alone.
    let waits = world
        .demand_function_scope(function)
        .expect("no duplicate global home in this test");
    assert_eq!(
        waits,
        vec![FactKey::CodeScoped(source_owner)],
        "once a home is found, only its CodeScoped wait should be named"
    );

    // The runtime prelude is itself a code unit in `self.code`, and it starts
    // `Pending` too; index it so every code in the world is `Indexed` before
    // checking the terminal case below.
    let prelude = world.runtime_prelude();
    assert!(
        world.demand(Job::IndexCode(prelude)),
        "the prelude should be demandable"
    );
    super::drive_harness::assert_resolved(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        "indexing the prelude should settle",
    );

    // A function no code publishes is the terminal dangling case: every code
    // is Indexed and none is the home, so the wait is legitimately empty and
    // the consumer falls back to waiting on `FunctionSource` itself.
    let dangling = world.reference_function(ModuleId::GLOBAL, "nope", 0);
    let waits = world
        .demand_function_scope(dangling)
        .expect("no duplicate global home in this test");
    assert!(
        waits.is_empty(),
        "a function published by no indexed code should have no scope wait, got {waits:?}"
    );
}

/// Drives the actual deadlock: a consumer of a function's source runs while
/// the global-module home code is still `Pending`, so its first execution
/// records the `CodeIndexed(home)` wait. The pure `demand_function_scope` test
/// proves that wait is named; this proves the WAKE closes — indexing the home
/// must re-run the consumer, which re-derives the now-`Indexed` home, waits on
/// `CodeScoped`, pulls `ScopeCode`, and finds the source that walk published.
///
/// The pending-first schedule is reached through production paths alone:
/// demanding `ExpandFunctionSource(function)` BEFORE `submit_code` puts it on
/// the agenda ahead of the `IndexCode` that submission enqueues, so its first
/// run genuinely sees the `Pending` home. This is why the arm-covered
/// `CodeIndexed` wait is never bundled with the terminal `FunctionSource`
/// wait: the scheduler wakes a waiter only when ALL its waits are satisfied,
/// so pairing the two would AND-block forever.
#[test]
fn compiler2_function_source_consumer_wakes_when_a_pending_global_home_indexes() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    // Reference the function and demand its expansion BEFORE the code exists,
    // so the job is agenda-ahead of the submission's IndexCode and runs first
    // against the still-Pending home.
    let function = world.reference_function(ModuleId::GLOBAL, "greet", 1);
    assert!(
        world.demand(Job::ExpandFunctionSource(function)),
        "expanding the function source should be demandable before its home code exists"
    );
    world.submit_code(
        Some("global_fn.fz".to_string()),
        "def greet(name), do: name\n".to_string(),
    );

    super::drive_harness::assert_resolved(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        "indexing the pending home must wake the waiting consumer and settle, not relocate the deadlock",
    );
    assert!(
        world.has_fact(&FactKey::FunctionSource(function)),
        "the woken scope walk must publish the function's source once its home is indexed and scoped"
    );
}

/// A real parse of `text`, standing in for a second source submission
/// without driving a whole second `IndexCode`/`ScopeCode` pass: two separate
/// top-level submissions that each declare `paused/1` are two homes
/// competing for one name, not an edit, so resubmission cannot stand in for
/// a body changing under a function that already has one.
fn quoted_source(source_name: &str, text: &str) -> super::source::QuotedSourceRoot {
    let tel = ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some(source_name), text);
    parse_quoted_program(&sources, version, &tel).expect("quoted parse should succeed")
}

/// A producer that is BLOCKED is wake-reachable through its own standing
/// waits, and the drain's fact->producer expansion must leave it alone -- even
/// when it is also REBASED.
///
/// The rebase flag is cleared only by a CONCLUDING run
/// (`Scheduler::complete`), so a job that is rebased while it stands on a wait
/// stays flagged until it concludes. With the rebased test ordered ahead of
/// the blocked test, every drain that reaches this producer re-enqueues it,
/// and it re-runs straight back into the wait it could not satisfy -- work
/// with no moved input behind it.
///
/// Re-demanding buys nothing that the graph does not already provide: the
/// shift marks the job rebased and dirties its claims, but a job whose unmet
/// wait names a producer that has yet to answer is not on the ready frontier,
/// so it is not queued. Its wait wakes it once that producer answers, and its
/// conclusion then re-derives the claims from the shifted ground.
///
/// The scenario is assembled from synthetic completions rather than a real
/// compile because the defect is about the DEMAND POLICY, not about any
/// particular job: `LowerFunction`/`LoweredBody` is used only because it is an
/// ordinary sole-producer arm of `World::demand_fact_producer`.
#[test]
fn compiler2_demand_leaves_a_blocked_producer_alone_even_when_it_is_rebased() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    // `FunctionDefined` is driven through the real `DefineFunction` job
    // rather than a hand-built fact, so the function's state genuinely
    // transitions to `Defined` -- the transition `DeriveFunctionContract`'s
    // own gate reads, not merely the fact map `complete_job` keeps.
    let owner = world.submit_code(Some("paused_v1.fz".to_string()), "def paused(x), do: x\n".to_string());
    world.demand(Job::ScopeCode(owner));
    let function = world.reference_function(ModuleId::GLOBAL, "paused", 1);
    world.demand(Job::DefineFunction(function));
    assert_eq!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved,
        "defining paused/1 should settle",
    );
    let lowered = FactKey::LoweredBody(function);
    let producer = Job::LowerFunction(function);

    // The producer runs, reads a replacing fact, and pauses on a wait nothing
    // will satisfy. It claims no output yet, so the fact it is mapped to
    // produce is genuinely still missing.
    let pause = || JobEffects {
        reads: vec![FactUse::current(FactKey::FunctionDefined(function))],
        waits: vec![FactUse::current(FactKey::FunctionContract(function))],
        ..JobEffects::default()
    };
    world.complete_job(producer.clone(), pause());

    // Recording that wait already demanded its producer, the instant it was
    // recorded (`World::demand_recorded_needs`, called unconditionally from
    // `complete_job`) -- no later drain or sweep is needed to surface it.
    assert_eq!(
        world.work_graph.pop().map(|(job, _)| job),
        Some(Job::DeriveFunctionContract(function)),
        "the paused producer's own standing wait must demand its producer immediately",
    );

    // Ground shifts under it: a second real body for `paused`, noted through
    // the same `ExecutionContext::note_function_source` call the scope walk
    // itself uses, then defined by running `DefineFunction` again -- the same
    // job the first definition ran. `FunctionDefined` is a replacing fact, so
    // this second, genuinely different, surface rebases the producer. Its
    // wait names a producer that has never run, so the producer is not on the
    // ready frontier and the shift does not queue it.
    let raw_source = world
        .function_source(function)
        .expect("paused/1 should have a published raw source after its first definition")
        .clone();
    let expanded_source = world
        .expanded_function_source(function)
        .expect("paused/1 should have a staged expanded source after its first definition")
        .clone();
    let second_body = quoted_source("paused_v2.fz", "def paused(x), do: x + 1\n");
    let mut ectx = super::drive::ExecutionContext::new(&mut world, &tel);
    ectx.note_function_source(
        function,
        FunctionSource {
            body: FunctionBody::Declared(second_body.clone()),
            ..raw_source
        },
    );
    ectx.note_expanded_function_source(
        function,
        FunctionSource {
            body: FunctionBody::Declared(second_body),
            ..expanded_source
        },
    );
    let effects = super::jobs::run(
        &mut super::drive::ExecutionContext::new(&mut world, &tel),
        &Job::DefineFunction(function),
    )
    .expect("redefining paused/1 from its second body should reproduce cleanly");
    assert!(
        effects.changed.contains(&FactKey::FunctionDefined(function)),
        "a genuinely different body must shift FunctionDefined, not just restate it",
    );
    world.complete_job(Job::DefineFunction(function), effects);
    assert_eq!(
        world.work_graph.pending_jobs(),
        0,
        "the shift leaves the blocked producer deferred; nothing is ready",
    );
    assert!(
        world.work_graph.rebased(&producer) && world.work_graph.blocked(&producer),
        "the scenario needs a producer that is blocked AND still flagged rebased",
    );
    // Recording the same standing wait again demands its producer again --
    // `DeriveFunctionContract` has still never run (`pause` claims no
    // output), so every recording of this wait keeps asking for it.
    world.complete_job(producer.clone(), pause());
    assert_eq!(
        world.work_graph.pop().map(|(job, _)| job),
        Some(Job::DeriveFunctionContract(function)),
        "the re-recorded standing wait must demand its never-run producer again",
    );
    assert_eq!(
        world.work_graph.pending_jobs(),
        0,
        "the demanded producer is the only thing ready; the blocked producer itself must not be"
    );

    // A root's own standing wait on the fact this producer is mapped to --
    // exactly what a blocked waiter presents -- demands that fact's producer
    // too. The map's arm is sole-producer, and a demand starts only a job
    // that has never run: the producer itself already ran (twice), so this
    // must leave it alone.
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    world.complete_job(
        Job::SeedRoot(root),
        JobEffects {
            waits: vec![FactUse::current(lowered)],
            ..JobEffects::default()
        },
    );

    let mut started = Vec::new();
    while let Some(job) = world.work_graph.pop().map(|(job, _)| job) {
        started.push(job);
    }
    assert!(
        !started.contains(&producer),
        "a blocked producer's standing waits ARE its wake source; recording a new demand must \
         never re-run it into the wait it just failed. Started: {started:?}",
    );
}

/// fz-kdt.63 / fz-kdt.69.2: what an `AnalyzeActivation` conclusion's SILENCE
/// means now depends on the fact, because the two facts know different things.
///
/// A callee's `Activation` is claimed only from evidence that arrived, so
/// silence about it is MISSING EVIDENCE, not proof the call is gone: it
/// survives a conclusion that omits it, and only a REBASED conclusion —
/// re-derived from ground that genuinely narrowed — may withdraw it.
///
/// A callsite's `CallSiteTargets` is published for every callsite the walk
/// REACHES, unresolved and all, so silence about one IS knowledge: the walk
/// no longer reaches it, and any conclusion withdraws it. Nothing about that
/// kind is preservable.
#[test]
fn an_omitted_callsite_edge_is_withdrawn_while_an_omitted_activation_stands() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let caller = world.reference_function(ModuleId::GLOBAL, "caller", 0);
    let callee = world.reference_function(ModuleId::GLOBAL, "callee", 0);
    let caller_key = super::identity::ActivationKey::from_inputs(root, caller, &[], world.types_mut());
    let callee_key = super::identity::ActivationKey::from_inputs(root, callee, &[], world.types_mut());
    let callsite = super::semantic::CallSiteKey {
        activation: caller_key.clone(),
        callsite: super::body::CallSiteId::from_u32(0),
    };
    let analyze = Job::AnalyzeActivation(caller_key);
    let ground = FactKey::LoweredBody(caller);
    let activation_claim = FactKey::Activation(callee_key);
    let edge_claims = [FactKey::CallSiteTargets(callsite)];

    let lower = |world: &mut World| {
        world.complete_job(
            Job::LowerFunction(caller),
            JobEffects {
                outputs: vec![FactKey::LoweredBody(caller)],
                changed: vec![FactKey::LoweredBody(caller)],
                ..JobEffects::default()
            },
        );
    };
    let analyze_publishing = |world: &mut World, outputs: Vec<FactKey>, changed: Vec<FactKey>| {
        world.complete_job(
            analyze.clone(),
            JobEffects {
                reads: vec![FactUse::current(ground.clone())],
                outputs,
                changed,
                ..JobEffects::default()
            },
        )
    };

    lower(&mut world);
    let mut first = vec![activation_claim.clone()];
    first.extend(edge_claims.iter().cloned());
    analyze_publishing(&mut world, first.clone(), first);
    let published = world.fact_revision(&activation_claim);
    assert!(
        published.is_some() && edge_claims.iter().all(|fact| world.has_fact(fact)),
        "the first conclusion should publish every claim",
    );

    // A rerun that still reaches the callee but no longer reaches the
    // callsite. Nothing about the ground moved.
    let paused = analyze_publishing(&mut world, vec![activation_claim.clone()], Vec::new());
    assert_eq!(
        world.fact_revision(&activation_claim),
        published,
        "a non-rebased conclusion that omits its Activation claim must leave it standing at its \
         own revision",
    );
    assert!(
        !paused
            .step
            .changed
            .iter()
            .any(|change| change.key == DependencyKey::Fact(activation_claim.clone())),
        "preserving a claim must move nothing: {:?}",
        paused.step.changed,
    );
    assert!(
        !paused.step.wakes.iter().any(|wake| wake.shift),
        "a preserved claim must rebase nobody: {:?}",
        paused.step.wakes,
    );
    for fact in &edge_claims {
        assert!(
            !world.has_fact(fact),
            "every reached callsite publishes an edge, so omitting {fact:?} is knowledge and \
             withdraws it",
        );
    }

    // Now the ground actually shifts: the body is re-lowered, which is a
    // replacing fact's content change and so a ground shift for its readers.
    lower(&mut world);
    assert!(
        world.work_graph.rebased(&analyze),
        "re-lowering the analyzed body must rebase the analysis",
    );

    let withdrawn = analyze_publishing(&mut world, Vec::new(), Vec::new());
    assert!(
        !world.has_fact(&activation_claim),
        "a rebased conclusion re-derives from the shifted ground, so omitting the Activation \
         claim withdraws it",
    );
    assert_eq!(
        withdrawn
            .step
            .changed
            .iter()
            .filter(
                |change| change.key == DependencyKey::Fact(activation_claim.clone()) && change.new_revision.is_none()
            )
            .count(),
        1,
        "the withdrawn claim must be reported as a retraction: {:?}",
        withdrawn.step.changed,
    );
}

/// fz-kdt.69.2: the third state moves the way a fact must. Re-emitting
/// `Unresolved` is quiet — no revision, no wake, so the extra publication a
/// total-emission walk makes costs the schedule nothing — while
/// unresolved -> resolved is a real content change that reaches every reader
/// subscribed to the edge.
#[test]
fn resolving_a_published_unresolved_edge_wakes_its_readers() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
    let caller = world.reference_function(ModuleId::GLOBAL, "caller", 0);
    let callee = world.reference_function(ModuleId::GLOBAL, "callee", 0);
    let caller_key = super::identity::ActivationKey::from_inputs(root, caller, &[], world.types_mut());
    let reader_key = super::identity::ActivationKey::from_inputs(root, callee, &[], world.types_mut());
    let callsite = super::semantic::CallSiteKey {
        activation: caller_key.clone(),
        callsite: super::body::CallSiteId::from_u32(0),
    };
    let edge = FactKey::CallSiteTargets(callsite.clone());
    let analyze = Job::AnalyzeActivation(caller_key);
    let reader = Job::AnalyzeActivation(reader_key);

    let publish = |world: &mut World, resolution: super::CallSiteAnswer| {
        let changed =
            world.define_callsite_targets(callsite.clone(), super::semantic::CallSiteTargets::of(&resolution));
        let completion = world.complete_job(
            analyze.clone(),
            JobEffects {
                outputs: vec![edge.clone()],
                changed: changed.then(|| edge.clone()).into_iter().collect(),
                ..JobEffects::default()
            },
        );
        (changed, completion)
    };

    let (first, _) = publish(
        &mut world,
        super::semantic::CallSiteResolution::Unresolved(super::semantic::PathResult::Unknown(
            super::semantic::UnknownWhy::Awaited,
        )),
    );
    assert!(first, "a reached callsite's first edge is a content change");
    world.complete_job(
        reader.clone(),
        JobEffects {
            reads: vec![FactUse::current(edge.clone())],
            ..JobEffects::default()
        },
    );

    let (repeat, quiet) = publish(
        &mut world,
        super::semantic::CallSiteResolution::Unresolved(super::semantic::PathResult::Unknown(
            super::semantic::UnknownWhy::Awaited,
        )),
    );
    assert!(!repeat, "re-emitting the same unresolved edge must move no revision");
    assert!(
        !quiet.step.wakes.iter().any(|wake| wake.job == reader),
        "and must wake nobody: {:?}",
        quiet.step.wakes,
    );

    let resolved = super::semantic::CallSiteResolution::Resolved(super::CallSiteSummary {
        last_resort: None,
        targets: vec![super::CallTargetSummary {
            selector: None,
            narrowed: false,
            callee: super::SelectedCallee::ProviderBoundary(callee),
            surface_inputs: Vec::new(),
            activation: None,
            activation_inputs: None,
            extern_params: None,
            extern_projects: None,
            return_ty: super::semantic::PathResult::Unknown(super::semantic::UnknownWhy::Awaited),
        }],
        return_ty: super::semantic::PathResult::Unknown(super::semantic::UnknownWhy::Awaited),
    });
    let (grew, wake) = publish(&mut world, resolved);
    assert!(grew, "unresolved -> resolved is a content change");
    assert!(
        wake.step.wakes.iter().any(|wake| wake.job == reader),
        "and it must reach the readers subscribed to the edge: {:?}",
        wake.step.wakes,
    );
}

#[test]
fn lowered_body_reads_share_one_allocation_not_a_fresh_clone() {
    use super::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};

    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("lowered_body_sharing.fz".into()),
        text: "def main(), do: 42\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(42));

    let main = compiler.root_function(root);
    let first = compiler.world().lowered_body(main);
    let second = compiler.world().lowered_body(main);
    assert!(
        Rc::ptr_eq(&first, &second),
        "two reads of one function's lowered body must share the producer's allocation, not each deep-clone it",
    );
}

/// A drained drive that still waits on a module's definition or interface
/// names that module and the first place the source referred to it. These
/// waits are forged on a module nothing ever defines.
#[test]
fn a_stalled_module_wait_names_the_module_and_its_reference() {
    for wait in [
        FactKey::ModuleDefined as fn(ModuleId) -> FactKey,
        FactKey::ModuleInterface,
    ] {
        let tel = ConfiguredTelemetry::new();
        let capture = Capture::new();
        capture.install(&tel, &[]);
        let mut world = World::new();
        let owner = world.submit_code(Some("missing.fz".to_string()), "require Missing\n".to_string());
        let missing = world.reference_module(crate::modules::identity::ModuleName::parse_dotted("Missing").unwrap());
        let reference = crate::source::Span {
            source_version: crate::source::SourceVersion::NONE,
            start: 0,
            end: 15,
        };
        world.note_module_reference_expectation(
            missing,
            super::InterfaceRequester {
                owner,
                module: ModuleId::GLOBAL,
                span: reference,
            },
        );
        let fact = wait(missing);
        world.complete_job(
            Job::ScopeCode(owner),
            JobEffects {
                waits: vec![FactUse::current(fact.clone())],
                ..JobEffects::default()
            },
        );

        super::drive::ExecutionContext::new(&mut world, &tel).report_unresolved_waits();

        let diagnostic = capture
            .last(&["fz", "diag", "error"])
            .unwrap_or_else(|| panic!("a stalled {fact:?} must be reported"));
        assert_eq!(
            super::drive_harness::metadata_str(&diagnostic, "code"),
            crate::diag::codes::RESOLVE_UNKNOWN_MODULE.0
        );
        assert_eq!(
            super::drive_harness::metadata_str(&diagnostic, "message"),
            "module `Missing` is not defined"
        );
        let primary = diagnostic.diagnostic.as_ref().expect("diagnostic payload").primary.span;
        assert_eq!(primary, reference, "the issue points at the reference, not nowhere");
    }
}

/// A wait the user's source cannot cause is the compiler's own stall, and is
/// reported as such rather than dropped.
#[test]
fn a_stalled_compiler_internal_wait_is_reported_as_an_internal_error() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let mut world = World::new();
    let owner = world.submit_code(Some("internal.fz".to_string()), "def main(), do: 0\n".to_string());
    world.complete_job(
        Job::ScopeCode(owner),
        JobEffects {
            waits: vec![FactUse::current(FactKey::CodeScoped(owner))],
            ..JobEffects::default()
        },
    );

    super::drive::ExecutionContext::new(&mut world, &tel).report_unresolved_waits();

    let diagnostic = capture
        .last(&["fz", "diag", "error"])
        .expect("an internal stall must be reported");
    assert_eq!(
        super::drive_harness::metadata_str(&diagnostic, "code"),
        crate::diag::codes::INTERNAL_UNRESOLVED_WAIT.0
    );
}

#[test]
fn deduped_job_facts_keep_the_first_occurrence_in_emission_order() {
    let defined = FactKey::ModuleDefined(ModuleId::GLOBAL);
    let interface = FactKey::ModuleInterface(ModuleId::GLOBAL);
    let indexed = FactKey::CodeIndexed(super::SourceOwner::for_test(0));

    let facts = vec![
        indexed.clone(),
        interface.clone(),
        indexed.clone(),
        defined.clone(),
        interface.clone(),
        defined.clone(),
    ];

    assert_eq!(super::world::dedupe_job_facts(facts), vec![indexed, interface, defined]);
}

#[test]
fn deduped_job_facts_keep_later_new_facts_after_a_dropped_repeat() {
    let defined = FactKey::ModuleDefined(ModuleId::GLOBAL);
    let interface = FactKey::ModuleInterface(ModuleId::GLOBAL);
    let indexed = FactKey::CodeIndexed(super::SourceOwner::for_test(0));

    let facts = vec![
        defined.clone(),
        defined.clone(),
        defined.clone(),
        interface.clone(),
        defined.clone(),
        indexed.clone(),
    ];

    assert!(super::world::dedupe_job_facts(Vec::new()).is_empty());
    assert_eq!(
        super::world::dedupe_job_facts(vec![defined.clone()]),
        vec![defined.clone()]
    );
    assert_eq!(super::world::dedupe_job_facts(facts), vec![defined, interface, indexed]);
}

#[test]
fn noting_interface_expectations_extends_the_stored_interface_and_ignores_repeats() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let module = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Noted".into(),
    ]));
    let expectation = |name: &str, arity| super::module_interface::InterfaceExpectation {
        name: name.to_string(),
        arity,
        kind: super::module_interface::InterfaceCallableKind::PublicFunction,
        requester: None,
    };

    world.note_module_interface_expectation(module, expectation("add", 2));
    world.note_module_interface_expectation(module, expectation("add", 2));
    world.note_module_interface_expectation(module, expectation("sub", 2));

    assert_eq!(
        world.module_interface(module).expectations(),
        &[expectation("add", 2), expectation("sub", 2)]
    );
}

#[test]
fn noting_an_interface_expectation_on_a_module_without_an_interface_creates_one() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let module = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Unseen".into(),
    ]));
    assert!(world.module_interface_if_present(module).is_none());

    world.note_module_interface_expectation(
        module,
        super::module_interface::InterfaceExpectation {
            name: "go".to_string(),
            arity: 0,
            kind: super::module_interface::InterfaceCallableKind::Macro,
            requester: None,
        },
    );

    assert_eq!(world.module_interface(module).expectations().len(), 1);
    assert!(world.module_interface(module).callables().is_empty());
}

fn named_module(world: &mut World, name: &str) -> ModuleId {
    world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![name.into()]))
}

/// `name`, with its `defexception` declaring `fields` published.
fn defined_exception(world: &mut World, name: &str, fields: &[&str]) -> ModuleId {
    let module = named_module(world, name);
    let fields = std::iter::once(EXCEPTION_FIELD)
        .chain(fields.iter().copied())
        .map(str::to_string)
        .collect();
    world.define_struct_def(
        module,
        super::structdef::StructDef {
            fields,
            defaults: Default::default(),
            span: crate::source::Span::DUMMY,
        },
    );
    module
}

/// A struct of `module` flagged as an exception, carrying `fields` besides.
fn exception_of(world: &mut World, module: ModuleId, fields: &[(&str, super::types::Ty)]) -> super::types::Ty {
    let flag = world.types_mut().bool_lit(true);
    let (mut names, mut tys): (Vec<String>, Vec<_>) = fields.iter().map(|(name, ty)| (name.to_string(), *ty)).unzip();
    names.push(EXCEPTION_FIELD.to_string());
    tys.push(flag);
    world.struct_value_ty(module, &names, &tys)
}

/// A handler reads what a program can raise, so a raise already recorded
/// changes nothing it reads and wakes no reader. An exception is asked for its
/// message through its module, so recording one also makes that module one a
/// value can name.
#[test]
fn a_raise_is_news_once_and_makes_its_exception_nameable() {
    let mut world = World::new();
    let root = RootId::for_test(0);
    let key_error = named_module(&mut world, "KeyError");

    let mut changed = Vec::new();
    let raised = Raised::Declared(key_error);
    world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
    assert_eq!(changed, [FactKey::NameableModules, FactKey::Raisable(root)]);
    assert!(world.nameable_modules().any(|module| module == key_error));

    let mut changed = Vec::new();
    let raised = Raised::Declared(key_error);
    world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
    assert_eq!(changed, [], "the same raise again is not news");

    let mut changed = Vec::new();
    world.note_raisable(root, RaiseKind::Throw, Raised::Anything, &mut changed);
    assert_eq!(changed, [FactKey::Raisable(root)], "a thrown value names no module");
    let mut changed = Vec::new();
    world.note_raisable(root, RaiseKind::Throw, Raised::Anything, &mut changed);
    assert_eq!(changed, []);
}

/// A handler reads the union of the shapes a program can raise, so a raise
/// whose shape that union already covers changes nothing a handler reads: it
/// is no news, wakes no reader, and leaves the handler's type as it was.
#[test]
fn a_raise_a_known_shape_already_covers_is_not_news() {
    let mut world = World::new();
    let root = RootId::for_test(0);
    let key_error = named_module(&mut world, "KeyError");
    let int = world.types_mut().int();
    let any_key_error = exception_of(&mut world, key_error, &[]);
    let with_key = exception_of(&mut world, key_error, &[("key", int)]);

    let mut changed = Vec::new();
    for raised in world.raised_by(&any_key_error) {
        world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
    }
    assert_eq!(changed, [FactKey::NameableModules, FactKey::Raisable(root)]);
    let handed = world.raisable_ty(root, RaiseKind::Error, &HandlerBinds::Every);

    let mut changed = Vec::new();
    for raised in world.raised_by(&with_key) {
        world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
    }
    assert_eq!(
        changed,
        [],
        "a KeyError that proves `key` is already a KeyError a handler is handed"
    );
    assert_eq!(world.raisable_ty(root, RaiseKind::Error, &HandlerBinds::Every), handed);
}

/// A raise of a shape the program's runtime raises already hand over changes
/// nothing a handler reads, once the declaration says what they hold. Until
/// then nothing says it, so the shape is kept.
#[test]
fn a_raise_its_declaration_already_covers_is_not_news() {
    let root = RootId::for_test(0);
    let news_of_a_built_key_error = |world: &mut World, key_error: ModuleId| {
        let any = world.types_mut().any();
        let flag = world.types_mut().bool_lit(true);
        let names = [EXCEPTION_FIELD, "key"].map(str::to_string);
        let built = world.struct_literal_ty(key_error, &names, &[flag, any]);
        world.note_raisable(root, RaiseKind::Error, Raised::Declared(key_error), &mut Vec::new());
        let mut changed = Vec::new();
        for raised in world.raised_by(&built) {
            world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
        }
        changed
    };

    let mut world = World::new();
    let key_error = defined_exception(&mut world, "KeyError", &["key"]);
    assert_eq!(news_of_a_built_key_error(&mut world, key_error), []);

    let mut world = World::new();
    let key_error = named_module(&mut world, "KeyError");
    assert_eq!(
        news_of_a_built_key_error(&mut world, key_error),
        [FactKey::Raisable(root)]
    );
}

/// A runtime raise of an exception some raise already hands over changes
/// nothing a handler reads, so no handler waits on its definition. Before the
/// definition publishes, only a shape that covers every exception of the
/// module is known to cover it.
#[test]
fn a_runtime_raise_a_known_shape_already_covers_is_not_news() {
    let root = RootId::for_test(0);
    let news_after_a_raise_of = |world: &mut World, key_error: ModuleId, raised: super::types::Ty| {
        for raised in world.raised_by(&raised) {
            world.note_raisable(root, RaiseKind::Error, raised, &mut Vec::new());
        }
        let mut changed = Vec::new();
        world.note_raisable(root, RaiseKind::Error, Raised::Declared(key_error), &mut changed);
        let waits = world
            .raisable_declarations(root, RaiseKind::Error, &HandlerBinds::Every)
            .count();
        (changed, waits)
    };

    let mut world = World::new();
    let key_error = defined_exception(&mut world, "KeyError", &["key"]);
    let built = world.declared_exception(key_error);
    assert_eq!(news_after_a_raise_of(&mut world, key_error, built), (vec![], 0));

    let mut world = World::new();
    let key_error = named_module(&mut world, "KeyError");
    let any_key_error = exception_of(&mut world, key_error, &[]);
    assert_eq!(news_after_a_raise_of(&mut world, key_error, any_key_error), (vec![], 0));

    let mut world = World::new();
    let key_error = named_module(&mut world, "KeyError");
    let any = world.types_mut().any();
    let with_key = exception_of(&mut world, key_error, &[("key", any)]);
    assert_eq!(
        news_after_a_raise_of(&mut world, key_error, with_key),
        (vec![FactKey::Raisable(root)], 1)
    );
}

/// A raise the runtime builds from a `defexception` is recorded as its module
/// alone: its shape is the declaration's, which a handler whose clauses bind
/// it reads once the definition has published, so the modules are listed for
/// that handler to wait on. A handler no clause of which binds it waits on
/// nothing and passes it on unshaped. A raise of any other value makes the
/// handler's type `any`, which waits on no definition.
#[test]
fn a_declared_raise_is_its_module_until_a_handler_reads_it() {
    let mut world = World::new();
    let root = RootId::for_test(0);
    let key_error = named_module(&mut world, "KeyError");
    let mut changed = Vec::new();
    world.note_raisable(root, RaiseKind::Error, Raised::Declared(key_error), &mut changed);
    assert_eq!(
        world
            .raisable_declarations(root, RaiseKind::Error, &HandlerBinds::Every)
            .collect::<Vec<_>>(),
        [key_error],
        "the handler waits on KeyError's definition"
    );
    assert_eq!(
        world
            .raisable_declarations(root, RaiseKind::Throw, &HandlerBinds::Every)
            .count(),
        0
    );
    let binds_none = HandlerBinds::Modules(Vec::new());
    assert_eq!(
        world.raisable_declarations(root, RaiseKind::Error, &binds_none).count(),
        0,
        "a handler whose clauses bind no KeyError waits on no definition"
    );
    let flag = world.types_mut().bool_lit(true);
    let identity = world.struct_value_ty(key_error, &[EXCEPTION_FIELD.to_string()], &[flag]);
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Error, &binds_none),
        Some(identity),
        "a KeyError no clause binds passes through as its module's exception, unshaped"
    );

    world.note_raisable(root, RaiseKind::Error, Raised::Anything, &mut changed);
    assert_eq!(
        world
            .raisable_declarations(root, RaiseKind::Error, &HandlerBinds::Every)
            .count(),
        0,
        "`any` needs no definition"
    );
    let any = world.types_mut().any();
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Error, &HandlerBinds::Every),
        Some(any)
    );
}

/// A raise reaches only the handlers of the program that makes it. A
/// macro's compiled program is a program of its own, so what the program it
/// expands can raise is no news to the macro's handlers, and the macro's
/// handlers need not wait for that program to be analysed.
#[test]
fn a_raise_is_news_only_to_its_own_program() {
    let mut world = World::new();
    let program = RootId::for_test(0);
    let macro_program = RootId::for_test(1);
    let key_error = defined_exception(&mut world, "KeyError", &[]);

    let mut changed = Vec::new();
    let raised = Raised::Declared(key_error);
    world.note_raisable(program, RaiseKind::Error, raised, &mut changed);
    assert!(changed.contains(&FactKey::Raisable(program)));
    assert!(!changed.contains(&FactKey::Raisable(macro_program)));
    assert_eq!(
        world.raisable_ty(macro_program, RaiseKind::Error, &HandlerBinds::Every),
        None
    );
    assert!(
        world
            .raisable_ty(program, RaiseKind::Error, &HandlerBinds::Every)
            .is_some()
    );
}

/// Each kind of raise is its own answer: a handler clause for a kind the
/// program never raises has nothing to run on. Within a kind the answer is
/// one struct per exception, until some raise hands over a value no
/// exception accounts for and the answer is `any`.
#[test]
fn a_kind_hands_a_handler_its_exceptions_until_something_else_is_raised() {
    let mut world = World::new();
    let root = RootId::for_test(0);
    let key_error = defined_exception(&mut world, "KeyError", &[]);
    let argument_error = defined_exception(&mut world, "ArgumentError", &[]);
    let mut changed = Vec::new();
    for kind in RaiseKind::ALL {
        assert_eq!(
            world.raisable_ty(root, kind, &HandlerBinds::Every),
            None,
            "nothing is raised yet"
        );
    }

    let raised = Raised::Declared(key_error);
    world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
    let raised = Raised::Declared(argument_error);
    world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
    let flag = world.types_mut().bool_lit(true);
    let exception = [EXCEPTION_FIELD.to_string()];
    let a_key_error = world.struct_literal_ty(key_error, &exception, &[flag]);
    let an_argument_error = world.struct_literal_ty(argument_error, &exception, &[flag]);
    let either = world.types_mut().union(a_key_error, an_argument_error);
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Error, &HandlerBinds::Every),
        Some(either)
    );
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Throw, &HandlerBinds::Every),
        None,
        "an error is not a throw"
    );
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Exit, &HandlerBinds::Every),
        None,
        "an error is not an exit"
    );

    world.note_raisable(root, RaiseKind::Error, Raised::Anything, &mut changed);
    let any = world.types_mut().any();
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Error, &HandlerBinds::Every),
        Some(any)
    );
}

/// A raised value is recorded by the exception modules it surely belongs to,
/// with the keys its type proves present and no memory of their values: a
/// field can hold another exception, and a fact that kept it would grow with
/// every wrapping. A value that might not be an exception is recorded as
/// anything.
#[test]
fn a_raised_value_is_an_exception_only_when_it_surely_is_one() {
    let mut world = World::new();
    let key_error = named_module(&mut world, "KeyError");
    let erlang_error = named_module(&mut world, "ErlangError");
    let point = named_module(&mut world, "Point");
    let int = world.types_mut().int();
    let any = world.types_mut().any();

    let a_key_error = exception_of(&mut world, key_error, &[("key", int)]);
    let key_error_shape = exception_of(&mut world, key_error, &[("key", any)]);
    assert_eq!(
        world.raised_by(&a_key_error),
        [Raised::Exception {
            module: key_error,
            shape: key_error_shape
        }],
        "the key is kept and its value is not"
    );

    let wrapped = exception_of(&mut world, erlang_error, &[("original", a_key_error)]);
    let wrapped_shape = exception_of(&mut world, erlang_error, &[("original", any)]);
    assert_eq!(
        world.raised_by(&wrapped),
        [Raised::Exception {
            module: erlang_error,
            shape: wrapped_shape
        }],
        "the wrapped exception is a field, not a second raise"
    );

    let either = world.types_mut().union(a_key_error, wrapped);
    let raised = world.raised_by(&either);
    assert_eq!(raised.len(), 2, "each exception once: {raised:?}");
    for (module, shape) in [(key_error, key_error_shape), (erlang_error, wrapped_shape)] {
        assert!(raised.contains(&Raised::Exception { module, shape }), "{raised:?}");
    }

    let a_point = world.struct_value_ty(point, &["x".to_string()], &[int]);
    assert_eq!(
        world.raised_by(&a_point),
        [Raised::Anything],
        "a struct that is not flagged is no exception"
    );
    let or_int = world.types_mut().union(a_key_error, int);
    assert_eq!(world.raised_by(&or_int), [Raised::Anything]);
    assert_eq!(world.raised_by(&any), [Raised::Anything]);
    let none = world.types_mut().none();
    assert_eq!(world.raised_by(&none), [], "a call nothing reaches raises nothing");
}

/// A raised exception that lost a key is not given it back, and two raises of
/// one module that prove different keys leave the handler the keys both prove.
#[test]
fn a_raised_exception_keeps_only_the_keys_its_raise_proves() {
    let mut world = World::new();
    let root = RootId::for_test(0);
    let key_error = named_module(&mut world, "KeyError");
    let int = world.types_mut().int();

    let with_key = exception_of(&mut world, key_error, &[("key", int)]);
    let without_key = exception_of(&mut world, key_error, &[]);
    let mut changed = Vec::new();
    for ty in [with_key, without_key] {
        for raised in world.raised_by(&ty) {
            world.note_raisable(root, RaiseKind::Error, raised, &mut changed);
        }
    }
    let bare = exception_of(&mut world, key_error, &[]);
    assert_eq!(
        world.raisable_ty(root, RaiseKind::Error, &HandlerBinds::Every),
        Some(bare),
        "the raise that lost `key` leaves the handler no `key`"
    );
}

/// An exception the runtime builds from a published `defexception` holds the
/// fields it declares and no other key, so a handler handed it never finds a
/// key the exception does not declare.
#[test]
fn an_exception_the_runtime_builds_holds_exactly_its_declared_fields() {
    let mut world = World::new();
    let key_error = defined_exception(&mut world, "KeyError", &["key", "term", "message"]);
    let shape = world.declared_exception(key_error);
    let any = world.types_mut().any();
    let declared = exception_of(&mut world, key_error, &[("key", any), ("term", any), ("message", any)]);
    assert!(
        world.types_mut().is_subtype(&shape, &declared),
        "it holds every declared field"
    );
    let holds_z = world
        .types_mut()
        .map(&[(super::types::MapKey::Atom("z".to_string()), any)]);
    assert!(
        world.types_mut().is_disjoint(&shape, &holds_z),
        "it holds no key KeyError does not declare"
    );
}

/// `delivers:` reaches the function's surface as the kind it names.
#[test]
fn an_extern_that_delivers_carries_its_kind() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("delivers.fz".to_string()),
        "extern \"fz\" defp fz_throw(any) :: none, delivers: :throw\nextern \"C\" defp abs(c_int) :: c_int\n"
            .to_string(),
    );
    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let delivers = |world: &mut World, name: &str| {
        let function = world.reference_function(ModuleId::GLOBAL, name, 1);
        assert!(world.demand(Job::DefineFunction(function)));
        assert!(matches!(
            super::drive::ExecutionContext::new(world, &tel).drive(),
            DriveOutcome::Resolved
        ));
        world.function_definition(function).1.extern_delivers
    };
    assert_eq!(delivers(&mut world, "fz_throw"), Some(RaiseKind::Throw));
    assert_eq!(delivers(&mut world, "abs"), None);
}

/// A publisher with two callee activations to feed, and the world's answer to
/// each conclusion it makes.
struct RowWithdrawalFixture {
    world: World,
    tel: ConfiguredTelemetry,
    publisher: Job,
    old: super::ActivationKey,
    new: super::ActivationKey,
    int: super::types::Ty,
    float: super::types::Ty,
    refused: Rc<std::cell::RefCell<Vec<(Job, super::ActivationKey)>>>,
}

impl RowWithdrawalFixture {
    fn new() -> Self {
        let tel = ConfiguredTelemetry::new();
        let refused = Rc::new(std::cell::RefCell::new(Vec::new()));
        let sink = Rc::clone(&refused);
        tel.attach_raw_event3::<World, Job, super::ActivationKey, _>(
            &["fz", "compiler2", "activation_inputs", "withdrawal_refused"],
            move |_, _, _, _, publisher, callee| sink.borrow_mut().push((publisher.clone(), callee.clone())),
        );
        let mut world = World::new();
        let root = world.submit_root(None, "main".to_string(), 0, super::ExecutableNeed::Value);
        let callee = world.reference_function(ModuleId::GLOBAL, "callee", 1);
        assert!(world.define_body_keying(
            callee,
            BodyKeying {
                recursive: false,
                consumes_callable_identity: true,
                cycle_supplied: crate::compiler2::ParamSet::default(),
                cycle_inputs_bounded: false,
            }
        ));
        assert!(world.define_input_demand(callee, unforwarded_demand(vec![DispatchDemand::Whole])));
        let int = world.types_mut().int();
        let float = world.types_mut().float();
        let old = world.activation_key(root, callee, &[int]);
        let new = world.activation_key(root, callee, &[float]);
        assert_ne!(old, new);
        let publisher = Job::AnalyzeActivation(world.activation_key(root, world.root_function(root), &[]));
        Self {
            world,
            tel,
            publisher,
            old,
            new,
            int,
            float,
            refused,
        }
    }

    /// The publisher concludes feeding `fed`, knowing it no longer feeds `withdrawn`.
    fn concludes(&mut self, fed: &[(&super::ActivationKey, super::types::Ty)], withdrawn: &[&super::ActivationKey]) {
        let effects = JobEffects {
            activation_input_contributions: fed.iter().map(|(key, ty)| ((*key).clone(), vec![*ty].into())).collect(),
            withdrawn_activations: withdrawn.iter().map(|key| (*key).clone()).collect(),
            ..JobEffects::default()
        };
        super::drive::ExecutionContext::new(&mut self.world, &self.tel).complete_job(self.publisher.clone(), effects);
    }

    fn feeds(&self, key: &super::ActivationKey) -> bool {
        self.world.activation_inputs_joined(key).is_some()
    }

    fn refusals(&self) -> usize {
        self.refused.borrow().len()
    }
}

/// An activation a re-analysis stops calling loses the publisher's row, and
/// with it the claim that the activation exists.
#[test]
fn a_callee_the_publisher_withdraws_loses_its_row_and_its_claim() {
    let mut f = RowWithdrawalFixture::new();
    let (old, new, int, float) = (f.old.clone(), f.new.clone(), f.int, f.float);
    f.concludes(&[(&old, int)], &[]);
    assert!(f.world.has_fact(&FactKey::ActivationInputs(old.clone())));

    f.concludes(&[(&new, float)], &[&old]);

    assert!(!f.feeds(&old), "the superseded callee has no row from the publisher");
    assert!(
        !f.world
            .job_outputs(&f.publisher)
            .contains(&FactKey::ActivationInputs(old))
    );
    assert!(f.feeds(&new), "the replacement is fed");
}

/// A publisher silent about a callee keeps feeding it: a callsite that is not
/// resolved this round is not a callsite that stopped calling.
#[test]
fn a_callee_the_publisher_is_silent_about_keeps_its_row() {
    let mut f = RowWithdrawalFixture::new();
    let (old, new, int, float) = (f.old.clone(), f.new.clone(), f.int, f.float);
    f.concludes(&[(&old, int)], &[]);

    f.concludes(&[(&new, float)], &[]);

    assert!(f.feeds(&old), "silence withdraws nothing");
    assert!(f.feeds(&new));
}

/// Callsite targets are replaced, so one can name a callee, drop it and name
/// it again. The row withdrawn once and added back is never withdrawn again:
/// each pair moves at most once, and every refusal is reported.
#[test]
fn a_row_withdrawn_and_added_back_is_not_withdrawn_again() {
    let mut f = RowWithdrawalFixture::new();
    let (old, new, int, float) = (f.old.clone(), f.new.clone(), f.int, f.float);
    f.concludes(&[(&old, int)], &[]);
    f.concludes(&[(&new, float)], &[&old]);
    assert!(!f.feeds(&old));
    assert_eq!(f.refusals(), 0, "the first withdrawal is the one the guard allows");

    f.concludes(&[(&old, int)], &[&new]);
    assert!(f.feeds(&old), "the row is added back");
    assert!(
        !f.feeds(&new),
        "withdrawing the other callee is a first withdrawal of that pair"
    );
    assert_eq!(f.refusals(), 0);

    f.concludes(&[(&new, float)], &[&old]);
    assert!(f.feeds(&old), "a reinstated pair is never withdrawn again");
    assert_eq!(
        *f.refused.borrow(),
        vec![(f.publisher.clone(), old)],
        "the refusal names the publisher and the callee it kept"
    );
}

/// What the pop gate reported for each park: the parked job, the reason that
/// queued it, and why it was parked.
type Repark = (Job, &'static str, fz_engine::ParkCause);

fn watch_reparks(tel: &ConfiguredTelemetry) -> Rc<std::cell::RefCell<Vec<Repark>>> {
    let reparks: Rc<std::cell::RefCell<Vec<_>>> = Default::default();
    let sink = Rc::clone(&reparks);
    tel.attach_raw_event3::<Job, super::JobStartCause, fz_engine::ParkCause, _>(
        &["fz", "compiler2", "job", "reparked"],
        move |_, _, _, job, cause, park| sink.borrow_mut().push((job.clone(), cause.reason().name(), *park)),
    );
    reparks
}

/// A popped job missing a gate is parked by the pop gate as `gate`, and the
/// repark names the reason that queued it.
#[test]
fn the_pop_gate_parks_a_job_missing_a_gate_as_gate() {
    let tel = ConfiguredTelemetry::new();
    let reparks = watch_reparks(&tel);
    let mut world = World::new();
    let function = world.reference_function(ModuleId::GLOBAL, "undefined", 0);
    let job = Job::DeriveFunctionContract(function);
    world.work_graph.enqueue(job.clone(), super::WorkStartReason::Ignition);

    let (started, cause) = world
        .pop_runnable(&tel)
        .expect("the gate's producer is demanded and runs");
    assert_ne!(started, job, "the gated job is parked, not run");
    assert_eq!(
        cause.reason(),
        fz_engine::WorkStart::Client(super::WorkStartReason::GateExpansion),
        "the producer runs under the gate detour that queued it"
    );

    assert_eq!(
        *reparks.borrow(),
        vec![(job, "ignition", fz_engine::ParkCause::Gate)],
        "FunctionDefined is missing, so the gate parks the job"
    );
    assert_eq!(world.work_graph.work_ledger().parked[fz_engine::ParkCause::Gate], 1);
}

/// A queued job whose last run read a concluded answer that is not there
/// again is parked as `read`; one that only waits on such an answer is parked
/// as `standing_wait`; one that does both is parked as `read`.
#[test]
fn the_pop_gate_parks_a_job_missing_an_answer_as_read_or_standing_wait() {
    use fz_engine::ParkCause::{Read, StandingWait};
    let tel = ConfiguredTelemetry::new();
    let reparks = watch_reparks(&tel);
    let mut world = World::new();
    let answer = |index| FactUse::concluded(FactKey::CodeIndexed(super::SourceOwner::for_test(index)));
    let reader = Job::IndexCode(super::SourceOwner::for_test(10));
    let waiter = Job::IndexCode(super::SourceOwner::for_test(11));
    let both = Job::IndexCode(super::SourceOwner::for_test(12));
    for (job, reads, waits) in [
        (&reader, vec![answer(0)], vec![]),
        (&waiter, vec![], vec![answer(1)]),
        (&both, vec![answer(2)], vec![answer(3)]),
    ] {
        world.complete_job(
            job.clone(),
            JobEffects {
                reads,
                waits,
                ..JobEffects::default()
            },
        );
        world.work_graph.enqueue(job.clone(), super::WorkStartReason::Ignition);
    }

    while world.pop_runnable(&tel).is_some() {}

    let parks: Vec<_> = reparks
        .borrow()
        .iter()
        .filter(|(job, ..)| [&reader, &waiter, &both].contains(&job))
        .map(|(job, _, park)| (job.clone(), *park))
        .collect();
    assert_eq!(
        parks,
        vec![(reader, Read), (waiter, StandingWait), (both, Read)],
        "each park site records its own cause"
    );
}

#[test]
fn a_reach_returns_to_a_caller_it_contains_and_to_no_other() {
    let mut world = World::new();
    let f = super::FunctionId::from_coordinate(0);
    let g = super::FunctionId::from_coordinate(1);
    let h = super::FunctionId::from_coordinate(2);
    let undefined = super::FunctionId::from_coordinate(3);
    world.define_static_reach(f, Rc::new([f, g].into_iter().collect()));
    world.define_static_reach(g, Rc::new([h].into_iter().collect()));

    assert!(world.reach_returns_to(f, g), "g is in f's reach");
    assert!(!world.reach_returns_to(f, h), "h is not in f's reach");
    assert!(world.reach_returns_to(f, f), "f's reach contains f: f is recursive");
    assert!(!world.reach_returns_to(g, g), "g's reach does not contain g");
    assert!(
        !world.reach_returns_to(undefined, f),
        "no reach defined: nothing returns"
    );
}

#[test]
fn alternate_pushes_in_one_recursive_step_close_over_the_same_tail() {
    let mut world = World::new();
    let root = world.submit_root(None, "scan".to_string(), 1, super::ExecutableNeed::Value);
    let function = world.root_function(root);
    world.define_body_keying(
        function,
        BodyKeying {
            recursive: true,
            cycle_inputs_bounded: false,
            consumes_callable_identity: true,
            cycle_supplied: crate::compiler2::ParamSet::default(),
        },
    );
    world.define_input_demand(function, unforwarded_demand(vec![DispatchDemand::Whole]));
    let nil = world.types_mut().empty_list();
    let key = world.activation_key(root, function, &[nil]);
    let tags = ["a", "b"].map(|atom| world.types_mut().atom_lit(atom));
    let saved = ["m", "n"].map(|atom| world.types_mut().atom_lit(atom));
    let push = |types: &mut Types, tail| {
        std::array::from_fn::<_, 2, _>(|i| {
            let payload = types.cons_cell(saved[i], tail);
            types.cons_cell(tags[i], payload)
        })
    };
    let language = world.types_mut().recursive(1, |types, tail| {
        let [a, b] = push(types, tail[0]);
        let frames = types.union(a, b);
        vec![types.union(nil, frames)]
    })[0];
    let publish = |world: &mut World, job, stacks: &[super::Ty]| {
        world.complete_job(
            job,
            JobEffects {
                activation_input_contributions: stacks.iter().map(|stack| (key.clone(), vec![*stack].into())).collect(),
                ..JobEffects::default()
            },
        );
    };
    publish(&mut world, Job::SeedRoot(root), &[nil]);
    for _ in 0..2 {
        let prior = world.activation_inputs_joined(&key).unwrap()[0];
        let alternatives = push(world.types_mut(), prior);
        publish(&mut world, Job::AnalyzeActivation(key.clone()), &alternatives);
    }
    let inferred = world.activation_inputs_joined(&key).unwrap()[0];
    assert!(
        world.types_mut().is_equivalent(&inferred, &language),
        "both pushes use the same stack, so either frame may follow the other at every depth"
    );
}

/// A scope as a module body sees it: `Kernel`'s `max/2` imported, as the
/// prelude imports it, and nothing else bound.
fn scope_importing_kernel_max(world: &mut World) -> (ModuleId, Namespace) {
    let kernel = world.reference_module(ModuleName::from_segments(vec!["Kernel".to_string()]));
    let max = world.reference_function(kernel, "max", 2);
    let scope = world.bind_import(Namespace::END, kernel, "max", 2, NamespaceSymbol::Function(max));
    (kernel, scope)
}

fn module_named(world: &mut World, name: &str) -> ModuleId {
    world.reference_module(ModuleName::from_segments(vec![name.to_string()]))
}

/// `module`'s own definition of `name/arity`, bound in front of `scope` as a
/// module's definitions are.
fn define_local(
    world: &mut World,
    scope: Namespace,
    module: ModuleId,
    name: &str,
    arity: usize,
) -> (FunctionId, Namespace) {
    let local = world.reference_function(module, name, arity);
    let scope = world.bind_namespace(scope, name, NamespaceSymbol::Function(local));
    (local, scope)
}

#[test]
fn imports_named_lists_bound_imports_and_the_kernel_forms_no_binding_names() {
    let mut world = World::new();
    let (kernel, scope) = scope_importing_kernel_max(&mut world);

    assert_eq!(
        world.imports_named(scope, "max"),
        vec![(2, kernel)],
        "an import binding names its module"
    );
    assert_eq!(
        world.imports_named(scope, "node"),
        vec![(0, kernel), (1, kernel)],
        "Kernel has no function for node, so its table names the arities while Kernel is imported"
    );
    assert_eq!(
        world.imports_named(Namespace::END, "node"),
        vec![],
        "a scope that imports nothing from Kernel imports none of its forms"
    );
}

#[test]
fn imports_named_leaves_out_an_arity_a_local_definition_hides() {
    let mut world = World::new();
    let (kernel, scope) = scope_importing_kernel_max(&mut world);
    let module = module_named(&mut world, "M");
    let (_, scope) = define_local(&mut world, scope, module, "max", 2);
    let (_, scope) = define_local(&mut world, scope, module, "node", 1);

    assert_eq!(world.imports_named(scope, "max"), vec![]);
    assert_eq!(
        world.imports_named(scope, "node"),
        vec![(0, kernel)],
        "the local node/1 hides only its own arity"
    );
}

/// What Elixir sets against each other when a function of `module` uses
/// `name/arity` bare in `scope`.
fn conflict_of_a_bare_use(
    world: &mut World,
    scope: Namespace,
    module: ModuleId,
    name: &str,
    arity: usize,
) -> Option<ImportConflict> {
    let user = BareUser {
        module,
        function: world.reference_function(module, "user", 0),
    };
    let callable = world.lookup_bare_callable(scope, name, arity)?;
    world.import_conflict(user, name, arity, &callable)
}

/// A scope importing `L.twice/1`, and `L`.
fn scope_importing_twice(world: &mut World) -> (ModuleId, Namespace) {
    let library = module_named(world, "L");
    let imported = world.reference_function(library, "twice", 1);
    let scope = world.bind_import(Namespace::END, library, "twice", 1, NamespaceSymbol::Function(imported));
    (library, scope)
}

#[test]
fn a_bare_name_reaches_the_newest_binding_and_names_the_other_as_its_rival() {
    let mut world = World::new();
    let (library, imported) = scope_importing_twice(&mut world);
    let module = module_named(&mut world, "M");
    let (local, local_in_front) = define_local(&mut world, imported, module, "twice", 1);

    let reaching_local = world.lookup_bare_callable(local_in_front, "twice", 1).unwrap();
    assert_eq!(reaching_local.reached, NamespaceSymbol::Function(local));
    assert_eq!(reaching_local.imported_from, None);
    assert_eq!(reaching_local.rival, Some(Rival::ImportFrom(library)));

    let (local, behind) = define_local(&mut world, Namespace::END, module, "twice", 1);
    let twice = world.reference_function(library, "twice", 1);
    let import_in_front = world.bind_import(behind, library, "twice", 1, NamespaceSymbol::Function(twice));
    let reaching_import = world.lookup_bare_callable(import_in_front, "twice", 1).unwrap();
    assert_eq!(reaching_import.reached, NamespaceSymbol::Function(twice));
    assert_eq!(reaching_import.imported_from, Some(library));
    assert_eq!(reaching_import.rival, Some(Rival::LocalDefinition(local)));

    let alone = world.lookup_bare_callable(imported, "twice", 1).unwrap();
    assert_eq!(alone.rival, None, "an import nothing else names has no rival");
}

#[test]
fn a_bare_use_of_a_local_function_conflicts_with_the_import_bound_behind_it() {
    let mut world = World::new();
    let (kernel, scope) = scope_importing_kernel_max(&mut world);
    let module = module_named(&mut world, "M");
    let (local, scope) = define_local(&mut world, scope, module, "max", 2);

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "max", 2),
        Some(ImportConflict {
            local,
            importer: kernel
        })
    );
}

#[test]
fn a_bare_use_conflicts_whichever_of_the_definition_and_the_import_is_newer() {
    let mut world = World::new();
    let module = module_named(&mut world, "M");
    let (local, scope) = define_local(&mut world, Namespace::END, module, "twice", 1);
    let library = module_named(&mut world, "L");
    let imported = world.reference_function(library, "twice", 1);
    let scope = world.bind_import(scope, library, "twice", 1, NamespaceSymbol::Function(imported));

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "twice", 1),
        Some(ImportConflict {
            local,
            importer: library
        }),
        "the import is in scope at the use, so Elixir dispatches through it and refuses the definition"
    );
}

#[test]
fn a_bare_use_of_a_local_function_conflicts_with_a_kernel_form_only_the_table_names() {
    let mut world = World::new();
    let (kernel, scope) = scope_importing_kernel_max(&mut world);
    let module = module_named(&mut world, "M");
    let (local, scope) = define_local(&mut world, scope, module, "node", 1);

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "node", 1),
        Some(ImportConflict {
            local,
            importer: kernel
        })
    );
}

#[test]
fn a_bare_use_conflicts_with_a_definition_a_macro_produced_after_the_user_captured_its_scope() {
    let mut world = World::new();
    let (library, scope) = scope_importing_twice(&mut world);
    let module = module_named(&mut world, "M");
    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "twice", 1),
        None,
        "a module that defines no twice/1 just calls the import"
    );

    let late = world.reference_declared_callable(module, "twice", 1, DeclaredCallableKind::Function);
    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "twice", 1),
        Some(ImportConflict {
            local: late,
            importer: library
        }),
        "the scope holds no binding of the definition, so the module answers for it"
    );
}

#[test]
fn a_module_that_declares_a_macro_of_the_name_is_not_asked_for_a_late_definition() {
    let mut world = World::new();
    let (_, scope) = scope_importing_twice(&mut world);
    let module = module_named(&mut world, "M");
    world.reference_declared_callable(module, "twice", 1, DeclaredCallableKind::Macro);

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "twice", 1),
        None,
        "a local macro against an import is another refusal of Elixir's, made at the use"
    );
}

#[test]
fn a_bare_use_of_another_arity_than_the_import_conflicts_with_nothing() {
    let mut world = World::new();
    let kernel = module_named(&mut world, "Kernel");
    let length = world.reference_function(kernel, "length", 1);
    let scope = world.bind_import(Namespace::END, kernel, "length", 1, NamespaceSymbol::Function(length));
    let module = module_named(&mut world, "M");
    let (_, scope) = define_local(&mut world, scope, module, "length", 2);

    assert_eq!(conflict_of_a_bare_use(&mut world, scope, module, "length", 2), None);
}

#[test]
fn a_bare_use_conflicts_with_no_import_that_excepts_the_name() {
    let mut world = World::new();
    let (kernel, prelude) = scope_importing_kernel_max(&mut world);
    let min = world.reference_function(kernel, "min", 2);
    let scope = world.replace_imports_of(prelude, kernel);
    let scope = world.bind_import_exception(scope, kernel, "max", 2);
    let scope = world.bind_import_exception(scope, kernel, "node", 1);
    let scope = world.bind_import(scope, kernel, "min", 2, NamespaceSymbol::Function(min));
    let module = module_named(&mut world, "M");
    let (_, scope) = define_local(&mut world, scope, module, "max", 2);
    let (_, scope) = define_local(&mut world, scope, module, "node", 1);

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "max", 2),
        None,
        "the import that replaced the prelude's left max/2 out"
    );
    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, module, "node", 1),
        None,
        "an excepted form is not one the table brings in"
    );
}

#[test]
fn imports_named_leaves_out_a_kernel_form_the_import_excepts() {
    let mut world = World::new();
    let (kernel, prelude) = scope_importing_kernel_max(&mut world);
    let min = world.reference_function(kernel, "min", 2);
    let scope = world.replace_imports_of(prelude, kernel);
    let scope = world.bind_import_exception(scope, kernel, "node", 1);
    let scope = world.bind_import(scope, kernel, "min", 2, NamespaceSymbol::Function(min));

    assert_eq!(
        world.imports_named(scope, "node"),
        vec![(0, kernel)],
        "`import Kernel, except: [node: 1]` imports node/0 only, as Elixir's quote records it"
    );
}

#[test]
fn an_import_that_replaces_an_excepting_one_brings_the_excepted_form_back() {
    let mut world = World::new();
    let (kernel, prelude) = scope_importing_kernel_max(&mut world);
    let min = world.reference_function(kernel, "min", 2);
    let scope = world.replace_imports_of(prelude, kernel);
    let scope = world.bind_import_exception(scope, kernel, "node", 1);
    let scope = world.bind_import(scope, kernel, "min", 2, NamespaceSymbol::Function(min));
    assert_eq!(world.imports_named(scope, "node"), vec![(0, kernel)]);

    let scope = world.replace_imports_of(scope, kernel);
    let scope = world.bind_import(scope, kernel, "min", 2, NamespaceSymbol::Function(min));
    assert_eq!(world.imports_named(scope, "node"), vec![(0, kernel), (1, kernel)]);
}

#[test]
fn code_outside_any_module_conflicts_with_no_import() {
    let mut world = World::new();
    let (_, scope) = scope_importing_kernel_max(&mut world);
    let (_, scope) = define_local(&mut world, scope, ModuleId::GLOBAL, "max", 2);

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, ModuleId::GLOBAL, "max", 2),
        None,
        "Elixir keeps its record on a module, and there is none"
    );
}

#[test]
fn a_modules_import_of_its_own_function_conflicts_with_nothing() {
    let mut world = World::new();
    let (kernel, scope) = scope_importing_kernel_max(&mut world);
    let (_, scope) = define_local(&mut world, scope, kernel, "node", 1);

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, kernel, "node", 1),
        None,
        "Kernel defining a name its own table lists"
    );
    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, kernel, "max", 2),
        None,
        "Kernel reaching its own max/2 through the prelude's import"
    );
}

#[test]
fn a_definition_of_another_module_than_the_users_conflicts_with_nothing() {
    let mut world = World::new();
    let (_, scope) = scope_importing_twice(&mut world);
    let module = module_named(&mut world, "M");
    let (_, scope) = define_local(&mut world, scope, module, "twice", 1);
    let nested = module_named(&mut world, "N");

    assert_eq!(
        conflict_of_a_bare_use(&mut world, scope, nested, "twice", 1),
        None,
        "Elixir reads only the definitions of the module it closes"
    );
}

#[test]
fn code_a_module_body_runs_conflicts_with_nothing() {
    let mut world = World::new();
    let (_, scope) = scope_importing_twice(&mut world);
    let module = module_named(&mut world, "M");
    let (_, scope) = define_local(&mut world, scope, module, "twice", 1);
    let evaluator = world.reference_function(module, definition_time::evaluator_name(0), 0);
    let user = BareUser {
        module,
        function: evaluator,
    };
    let callable = world.lookup_bare_callable(scope, "twice", 1).unwrap();

    assert_eq!(
        world.import_conflict(user, "twice", 1, &callable),
        None,
        "a module body is no function, and Elixir records no use outside one"
    );
}

#[test]
fn a_bare_use_of_a_local_macro_is_not_this_conflict() {
    let mut world = World::new();
    let (_, scope) = scope_importing_twice(&mut world);
    let module = module_named(&mut world, "M");
    let local = world.reference_function(module, "twice", 1);
    let scope = world.bind_namespace(scope, "twice", NamespaceSymbol::Macro(local));

    assert_eq!(conflict_of_a_bare_use(&mut world, scope, module, "twice", 1), None);
}

/// What compiling `source` and running its `main/0` through the interpreter
/// comes to: its value, or the code and message of the diagnostic that
/// refuses it.
fn value_or_refusal(source: &str) -> Result<i64, (String, String)> {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("bare_name.fz".into()),
        text: source.into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).map_err(|_| {
        let event = diagnostics
            .last(&["fz", "diag", "error"])
            .expect("the refusal is a diagnostic");
        (
            super::drive_harness::metadata_str(&event, "code").to_string(),
            super::drive_harness::metadata_str(&event, "message").to_string(),
        )
    })
}

const LIBRARY_WITH_G: &str = "defmodule L do\n def g(x), do: x * 1000\nend\n";
const GENERATES_G: &str =
    "defmodule Gen do\n defmacro gen_g() do\n  quote do\n   def g(x), do: x + 1\n  end\n end\nend\n";

fn import_conflict_refusal(importer_and_name: &str) -> Result<i64, (String, String)> {
    Err((
        "resolve/import-conflict".to_string(),
        format!("imported {importer_and_name} conflicts with local function"),
    ))
}

#[test]
fn a_function_that_uses_a_bare_name_its_module_defines_below_an_import_is_refused_in_every_order() {
    let import = " import L\n";
    let definition = " def g(x), do: x + 1\n";
    let user = " def f(), do: g(1)\n";
    for body in [
        [import, definition, user],
        [import, user, definition],
        [definition, import, user],
    ] {
        let source = format!(
            "{LIBRARY_WITH_G}defmodule M do\n{}end\ndef main(), do: M.f()\n",
            body.concat()
        );
        assert_eq!(value_or_refusal(&source), import_conflict_refusal("L.g/1"), "{source}");
    }
}

#[test]
fn an_import_written_below_the_function_that_uses_the_name_leaves_the_use_alone() {
    let source = format!(
        "{LIBRARY_WITH_G}defmodule M do\n def f(), do: g(1)\n import L\n def g(x), do: x + 1\nend\ndef main(), do: M.f()\n"
    );
    assert_eq!(
        value_or_refusal(&source),
        Ok(2),
        "the import is not in scope at the use, so the use is the module's own g/1"
    );
}

#[test]
fn a_bare_name_read_past_an_import_that_moved_the_scope_is_refused_like_any_other() {
    // The import is not in the scope the function captured: it stands between
    // two of its clauses, or inside its body.
    let refused = [
        " def f(0), do: 0\n import L\n def f(x), do: g(x)\n",
        " def f(0), do: 0\n import L\n def f(x), do: (&g/1).(x)\n",
        " def f(x) do\n  import L\n  g(x)\n end\n",
        " def f(x) do\n  import L\n  (&g/1).(x)\n end\n",
    ];
    for user in refused {
        let source =
            format!("{LIBRARY_WITH_G}defmodule M do\n{user} def g(x), do: x + 1\nend\ndef main(), do: M.f(1)\n");
        assert_eq!(value_or_refusal(&source), import_conflict_refusal("L.g/1"), "{source}");
    }
}

#[test]
fn a_clause_above_an_import_uses_the_modules_own_function() {
    let source = format!(
        "{LIBRARY_WITH_G}defmodule M do\n def f(1), do: g(1)\n import L\n def f(x), do: x\n def g(x), do: x + 1\nend\ndef main(), do: M.f(1)\n"
    );
    assert_eq!(value_or_refusal(&source), Ok(2));
}

#[test]
fn a_definition_a_macro_produces_after_the_function_that_uses_its_name_is_refused() {
    let source = format!(
        "{LIBRARY_WITH_G}{GENERATES_G}defmodule M do\n import L\n require Gen\n def f(), do: g(1)\n Gen.gen_g()\nend\ndef main(), do: M.f()\n"
    );
    assert_eq!(value_or_refusal(&source), import_conflict_refusal("L.g/1"));
}

#[test]
fn a_guard_that_uses_a_bare_name_its_module_defines_and_an_import_names_is_refused() {
    let clause_guard = "defmodule M do\n def node(x), do: x + 1\n def f(x) when node(x) == 2, do: 1\n def f(_), do: 0\nend\ndef main(), do: M.f(1)\n";
    assert_eq!(value_or_refusal(clause_guard), import_conflict_refusal("Kernel.node/1"));

    let case_guard = "defmodule M do\n def node(x), do: x + 1\n def f(x) do\n  case x do\n   y when node(y) == 2 -> 1\n   _ -> 0\n  end\n end\nend\ndef main(), do: M.f(1)\n";
    assert_eq!(value_or_refusal(case_guard), import_conflict_refusal("Kernel.node/1"));
}

#[test]
fn a_bare_name_that_reaches_an_imported_macro_is_refused_when_the_module_defines_a_function_of_it() {
    let source = "defmodule L do\n defmacro twice(x), do: quote(do: unquote(x) * 2)\nend\n\
                  defmodule M do\n import L\n def f(), do: twice(1)\n def twice(x), do: x + 100\nend\n\
                  def main(), do: M.f()\n";
    assert_eq!(value_or_refusal(source), import_conflict_refusal("L.twice/1"));
}

#[test]
fn a_bare_name_a_module_body_statement_uses_is_not_an_import_conflict() {
    let source = format!(
        "{LIBRARY_WITH_G}defmodule M do\n import L\n def g(x), do: x + 1\n IO.inspect(g(1))\n def f(), do: M.g(1)\nend\ndef main(), do: M.f()\n"
    );
    let outcome = value_or_refusal(&source);
    assert_ne!(
        outcome,
        import_conflict_refusal("L.g/1"),
        "a module body is no function: Elixir records no use there"
    );
}
