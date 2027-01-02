use super::{CodeSubmission, Compiler2, Job, SourceOwner, World};
use crate::exec::runtime::{DbgCapture, ProcessExitCapture};
use crate::fast_hash::{HashMap, HashSet};
use crate::ir_interp::{
    tests_support_dtor_fired, tests_support_dtor_last_payload, tests_support_dtor_reset, tests_support_lock,
};
use crate::source::{SourceMap, SourceVersion};
use crate::telemetry::{Capture, ConfiguredTelemetry, EventKind};
use fz_engine::DriveOutcome;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::time::Duration;

struct ContractCase<'a> {
    name: &'a str,
    source_name: &'a str,
    source_text: &'a str,
}

#[test]
fn submissions_return_stable_owners_backed_by_exact_immutable_versions() {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    let unnamed = compiler.submit_code(CodeSubmission {
        name: None,
        text: "def unnamed(), do: 1\n".into(),
    });
    let named = compiler.submit_code(CodeSubmission {
        name: Some("named.fz".into()),
        text: "def named(), do: 2\n".into(),
    });
    let scoped_prelude = compiler.submit_scoped_prelude(CodeSubmission {
        name: Some("prelude:test.fz".into()),
        text: "def helper(), do: 3\n".into(),
    });

    assert_ne!(unnamed, named);
    assert_ne!(named, scoped_prelude);
    let versions = [unnamed, named, scoped_prelude].map(|owner| {
        compiler
            .world()
            .source_version(owner)
            .expect("every submitted owner has one immutable version")
    });
    assert_ne!(versions[0], versions[1]);
    assert_ne!(versions[1], versions[2]);

    let source_map = compiler.source_map();
    let source_map = source_map.borrow();
    assert_eq!(source_map.name(versions[0]), None);
    assert_eq!(source_map.code(versions[0]).bytes.as_ref(), "def unnamed(), do: 1\n");
    assert_eq!(source_map.name(versions[1]), Some("named.fz"));
    assert_eq!(source_map.code(versions[1]).bytes.as_ref(), "def named(), do: 2\n");
    assert_eq!(source_map.name(versions[2]), Some("prelude:test.fz"));
    assert_eq!(source_map.code(versions[2]).bytes.as_ref(), "def helper(), do: 3\n");
}

#[test]
fn a_quoted_node_carries_no_place_of_its_own_in_interpreter_and_native_execution() {
    let source = r#"def main() do
  {_, meta, _} = quote do: 40 + 2
  if Keyword.has_key?(meta, :__fz_span__), do: 1, else: 0
end
"#;
    let telemetry = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&telemetry, &["fz", "diag"]);
    let exits = ProcessExitCapture::new();
    exits.install(&telemetry);
    let mut compiler = Compiler2::new(telemetry);
    compiler.submit_code(CodeSubmission {
        name: Some("ordinary_quote_metadata.fz".into()),
        text: source.into(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });

    assert_eq!(
        compiler.run_root_interp(root),
        Ok(0),
        "quoted code takes the place of the call that expands it, so a quote writes none: {:?}",
        diagnostics.events()
    );
    compiler.run_root_jit(root).expect("native quote execution");
    assert_eq!(
        exits.last().expect("native root exit").halt_value,
        0,
        "native execution builds the same metadata the interpreter does, with no place in it"
    );
}

#[test]
fn severing_the_only_recursive_entry_withdraws_the_cycle_and_reattaches_retained_bodies() {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("rooted_recursive_membership.fz".into()),
        text: "defmodule Cycle do\ndef first(n) do\n if n == 0, do: 42, else: second(n - 1)\nend\ndef second(n), do: first(n)\nend\n".into(),
    });
    compiler.submit_code(CodeSubmission {
        name: Some("rooted_recursive_main.fz".into()),
        text: "require Cycle\ndef main(), do: Cycle.first(2)\n".into(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(42), "{:?}", diagnostics.events());
    let before = compiler.retained_backend_program(root);
    let module = compiler
        .world_mut()
        .reference_module(crate::modules::identity::ModuleName::parse_dotted("Cycle").unwrap());
    let first = compiler.world_mut().reference_function(module, "first", 1);
    let second = compiler.world_mut().reference_function(module, "second", 1);
    let recursive = before
        .executables()
        .iter()
        .filter(|body| [first, second].contains(&body.key.activation.function))
        .cloned()
        .collect::<Vec<_>>();
    assert!(recursive.iter().any(|body| body.key.activation.function == first));
    assert!(recursive.iter().any(|body| body.key.activation.function == second));
    compiler.submit_code(CodeSubmission {
        name: Some("rooted_recursive_cut.fz".into()),
        text: "def main(), do: 7\n".into(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    let detached = compiler.retained_backend_program(root);
    assert!(
        detached
            .executables()
            .iter()
            .all(|body| ![first, second].contains(&body.key.activation.function))
    );
    compiler.submit_code(CodeSubmission {
        name: Some("rooted_recursive_reattach.fz".into()),
        text: "require Cycle\ndef main(), do: Cycle.first(2)\n".into(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(42), "{:?}", diagnostics.events());
    let reattached = compiler.retained_backend_program(root);
    for body in &recursive {
        let retained = reattached
            .executable(&body.key, compiler.world().types())
            .expect("the same recursive specialization returns");
        assert!(Rc::ptr_eq(body, retained));
        assert!(Rc::ptr_eq(
            body,
            before.executable(&body.key, compiler.world().types()).unwrap()
        ));
    }
}

#[test]
fn reached_leaf_edit_preserves_unchanged_root_atom_allocations() {
    let telemetry = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(telemetry);
    compiler.set_output(DbgCapture::new().sink());
    compiler.submit_code(CodeSubmission {
        name: Some("root_atom_sharing.fz".into()),
        text: "def left(), do: 1\ndef right(), do: :retained_atom\ndef main() do\n dbg(right())\n left()\nend\n".into(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(1));
    let original = compiler.retained_backend_program(root);
    let original_atom = original
        .atom_names
        .iter()
        .find(|name| name.as_str() == "retained_atom")
        .unwrap();
    compiler.submit_code(CodeSubmission {
        name: Some("root_atom_leaf_edit.fz".into()),
        text: "def left(), do: 2\n".into(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(2));
    let changed = compiler.retained_backend_program(root);
    let changed_atom = changed
        .atom_names
        .iter()
        .find(|name| name.as_str() == "retained_atom")
        .unwrap();
    assert_eq!(
        original_atom.as_ptr(),
        changed_atom.as_ptr(),
        "a reached leaf edit must retain the allocation of an unchanged sibling's atom contribution"
    );
}

#[test]
fn backend_member_survives_reachable_sibling_insertion_and_withdrawal() {
    use super::artifact::{BackendBody, BackendExecutable, BackendTail, CallEdge};
    use super::pull::ProductKey;

    fn target(executable: &BackendExecutable) -> super::ExecutableKey {
        let BackendBody::Clauses { entries, .. } = &executable.body else {
            panic!("right has a function body");
        };
        entries
            .values()
            .find_map(|entry| match &entry.tail {
                BackendTail::DirectCall {
                    target: CallEdge::Direct(edge),
                    ..
                } => edge.callee.local().cloned(),
                _ => None,
            })
            .expect("right directly calls zleaf")
    }

    let telemetry = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&telemetry, &["fz", "diag"]);
    let mut compiler = Compiler2::new(telemetry);
    let aleaf = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "aleaf", 0);
    compiler.submit_code(CodeSubmission {
        name: Some("backend_member_identity.fz".into()),
        text: "def aleaf(), do: 1\ndef left(), do: 1\ndef right(), do: zleaf()\ndef zleaf(), do: 41\ndef main(), do: left() + right()\n".into(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(42));
    let right = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "right", 0);
    let left = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "left", 0);
    let zleaf = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "zleaf", 0);
    let original = compiler.retained_backend_program(root);
    assert!(
        !original
            .executables()
            .iter()
            .any(|member| member.key.activation.function == aleaf)
    );
    let member = original
        .executables()
        .iter()
        .find(|member| member.key.activation.function == right)
        .unwrap();
    let key = ProductKey::BackendExecutable(member.key.clone());
    let generation = compiler.retained_product_generation(root, &key);
    let original_target = target(member);

    let mut previous_left = Rc::clone(
        original
            .executables()
            .iter()
            .find(|member| member.key.activation.function == left)
            .unwrap(),
    );
    for (text, leaf_present) in [
        ("def aleaf(), do: 1\ndef left(), do: aleaf()\n", true),
        ("def left(), do: 1\n", false),
    ] {
        compiler.submit_code(CodeSubmission {
            name: Some("backend_member_sibling_edit.fz".into()),
            text: text.into(),
        });
        assert_eq!(compiler.run_root_interp(root), Ok(42), "{:?}", diagnostics.events());
        let changed = compiler.retained_backend_program(root);
        assert_eq!(
            changed
                .executables()
                .iter()
                .any(|member| member.key.activation.function == aleaf),
            leaf_present,
            "the edit must actually insert or withdraw its new reachable member"
        );
        let changed_left = changed
            .executables()
            .iter()
            .find(|member| member.key.activation.function == left)
            .unwrap();
        assert!(
            !Rc::ptr_eq(&previous_left, changed_left),
            "the edited body must move while right remains shared"
        );
        previous_left = Rc::clone(changed_left);
        let retained = changed
            .executables()
            .iter()
            .find(|member| member.key.activation.function == right)
            .unwrap();
        assert_eq!(
            compiler.retained_product_generation(root, &key),
            generation,
            "the sibling edit moves no local backend dependency"
        );
        assert_eq!(
            target(retained),
            original_target,
            "adding or withdrawing an earlier member cannot rename right's zleaf target"
        );
        assert!(
            Rc::ptr_eq(member, retained),
            "root membership changes must share the unchanged complete backend allocation"
        );
    }
    let original_leaf = original
        .executables()
        .iter()
        .find(|member| member.key.activation.function == zleaf)
        .unwrap();
    compiler.submit_code(CodeSubmission {
        name: Some("backend_leaf_edit.fz".into()),
        text: "def zleaf(), do: 42\n".into(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(43));
    let leaf_changed = compiler.retained_backend_program(root);
    let changed_leaf = leaf_changed
        .executables()
        .iter()
        .find(|member| member.key.activation.function == zleaf)
        .unwrap();
    assert!(
        !Rc::ptr_eq(original_leaf, changed_leaf),
        "a changed leaf body cannot reuse stale instructions"
    );
    let retained_right = leaf_changed
        .executables()
        .iter()
        .find(|member| member.key.activation.function == right)
        .unwrap();
    assert_eq!(target(retained_right), original_target);
    assert!(
        Rc::ptr_eq(member, retained_right),
        "a changed target body with equal ABI needs no caller rewrite"
    );
    compiler.submit_code(CodeSubmission {
        name: Some("backend_right_edit.fz".into()),
        text: "def right(), do: 43\n".into(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(44));
    let right_changed = compiler.retained_backend_program(root);
    let changed_right = right_changed
        .executables()
        .iter()
        .find(|member| member.key.activation.function == right)
        .unwrap();
    assert!(
        !Rc::ptr_eq(member, changed_right),
        "a relevant right edit must publish its new complete body"
    );
    assert!(
        !right_changed
            .executables()
            .iter()
            .any(|member| member.key.activation.function == zleaf),
        "removing right's edge withdraws its unneeded former target"
    );
    assert!(Rc::ptr_eq(
        &previous_left,
        right_changed
            .executables()
            .iter()
            .find(|member| member.key.activation.function == left)
            .unwrap()
    ));
}

#[test]
fn compiler2_can_own_configured_telemetry() {
    fn requires_owned_configured_telemetry(_: Compiler2<ConfiguredTelemetry>) {}

    requires_owned_configured_telemetry(Compiler2::new(ConfiguredTelemetry::new()));
}

#[test]
fn backend_construction_identity_survives_sibling_wrapper_insertion_and_withdrawal() {
    let telemetry = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&telemetry, &["fz", "diag"]);
    let mut compiler = Compiler2::new(telemetry);
    let output = DbgCapture::new();
    compiler.set_output(output.sink());
    let aleaf = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "aleaf", 0);
    compiler.submit_code(CodeSubmission {
        name: Some("backend_construction_identity.fz".into()),
        text: "def left(), do: 1\ndef right(), do: fn x -> x + 41 end\ndef main() do\n f = right()\n dbg(f)\n left() + f.(0)\nend\n".into(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(42), "{:?}", diagnostics.events());
    let right = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "right", 0);
    let original = compiler.retained_backend_program(root);
    let member = original
        .executables()
        .iter()
        .find(|member| member.key.activation.function == right)
        .unwrap();
    let wrapper = member
        .construction_wrappers
        .first()
        .expect("printing the callable requires a first-class construction");
    let identity = wrapper.identity.clone();
    let generation =
        compiler.retained_product_generation(root, &super::pull::ProductKey::BackendExecutable(member.key.clone()));
    let original_count = original.construction_wrappers().len();
    let old_ordinal = original
        .construction_index(&identity, compiler.world().types())
        .unwrap();
    for (text, added) in [
        (
            "def aleaf(), do: fn x -> x + 1 end\ndef left() do\n f = aleaf()\n dbg(f)\n f.(0)\nend\n",
            true,
        ),
        ("def left(), do: 1\n", false),
    ] {
        compiler.submit_code(CodeSubmission {
            name: Some("backend_construction_sibling_edit.fz".into()),
            text: text.into(),
        });
        assert_eq!(compiler.run_root_interp(root), Ok(42), "{:?}", diagnostics.events());
        let changed = compiler.retained_backend_program(root);
        assert_eq!(
            changed
                .executables()
                .iter()
                .any(|member| member.key.activation.function == aleaf),
            added
        );
        assert_eq!(
            changed.construction_wrappers().len(),
            original_count + usize::from(added),
            "the edit must actually add or remove one independent construction"
        );
        let ordinal = changed
            .construction_index(&identity, compiler.world().types())
            .expect("right still owns its exact construction");
        assert_eq!(
            ordinal,
            old_ordinal + usize::from(added),
            "only the consumer-local runtime projection renumbers"
        );
        assert!(
            Rc::ptr_eq(wrapper, &changed.construction_wrappers()[ordinal]),
            "the exact wrapper payload is shared across sibling membership edits"
        );
        let retained = changed
            .executables()
            .iter()
            .find(|member| member.key.activation.function == right)
            .unwrap();
        assert!(
            Rc::ptr_eq(member, retained),
            "constructor instructions retain their stable typed wrapper reference"
        );
        assert_eq!(
            compiler.retained_product_generation(root, &super::pull::ProductKey::BackendExecutable(member.key.clone())),
            generation
        );
    }
}

/// How many first-class constructions the backend program of `text`'s `main/0` holds.
fn construction_wrappers_of(text: &str) -> usize {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("guard_helper_construction.fz".into()),
        text: text.into(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect("the program runs");
    compiler.retained_backend_program(root).construction_wrappers().len()
}

#[test]
fn a_guard_helper_that_tests_a_callable_is_read_as_questions_so_the_callable_is_never_constructed() {
    let through_a_helper = "\
def small?(f) when is_function(f), do: true
def small?(_), do: false
def run(g, x) when small?(g), do: g.(x, x)
def run(_, _), do: :other
def main() do
  run(fn a, b -> a + b end, 3)
end
";
    let through_a_guard_clause = "\
def run(g, x) when is_function(g), do: g.(x, x)
def run(_, _), do: :other
def main() do
  run(fn a, b -> a + b end, 3)
end
";

    assert_eq!(construction_wrappers_of(through_a_guard_clause), 0);
    assert_eq!(
        construction_wrappers_of(through_a_helper),
        0,
        "a helper's clauses are the caller's questions, so the helper is not called with a first-class callable"
    );
}

#[test]
fn a_guard_or_of_callable_type_tests_is_one_type_question_that_does_not_read_the_callable() {
    let program = |guard: &str| {
        format!(
            "\
def callable?(f) when is_function(f), do: true
def callable?(_), do: false
def run(g, x) when {guard}, do: x
def run(_, _), do: :other
def main() do
  run(fn a, b -> a + b end, 3)
end
"
        )
    };

    for guard in [
        "is_function(g)",
        "is_function(g) or is_atom(g)",
        "callable?(g) or is_atom(g)",
    ] {
        assert_eq!(
            construction_wrappers_of(&program(guard)),
            0,
            "`{guard}`: each side tests one type of g, so the or is one type question and no guard reads the callable"
        );
    }
}

#[test]
fn a_guard_or_whose_left_side_may_raise_is_still_one_guard_that_reads_the_callable() {
    let program = "\
def run(g, x) when hd(x) == 1 or is_function(g), do: x
def run(_, _), do: :other
def main() do
  run(fn a, b -> a + b end, [1])
end
";

    assert_eq!(
        construction_wrappers_of(program),
        1,
        "an exception on the left ends the guard, so the sides cannot be rows and the guard runs whole"
    );
}

#[test]
fn compiler2_contract_harness_keeps_code_ingest_isolated_from_production_compiler() {
    for case in [
        ContractCase {
            name: "inline_main",
            source_name: "inline_main.fz",
            source_text: include_str!("../../fixtures/00009_no_runtime.fz"),
        },
        ContractCase {
            name: "fixture_add1",
            source_name: "fixtures/00382_add1_call_fuse.fz",
            source_text: include_str!("../../fixtures/00382_add1_call_fuse.fz"),
        },
    ] {
        run_contract(case);
    }
}

#[test]
fn compiler2_root_drive_timeout_reports_the_configured_limit() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_drive_timeout(Duration::ZERO);
    compiler.submit_code(CodeSubmission {
        name: Some("timeout_main.fz".to_string()),
        text: "def main(), do: 0\n".to_string(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });

    let error = compiler
        .run_root_interp(root)
        .expect_err("zero drive timeout should abort before compiler work runs");
    assert!(
        error.to_string().contains("exceeded 0 ms CPU drive limit after 0 jobs"),
        "timeout should report the configured compiler drive limit, got: {error}"
    );
}

#[test]
fn compiler2_drive_honors_the_configured_timeout() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_drive_timeout(Duration::ZERO);
    compiler.submit_code(CodeSubmission {
        name: Some("timeout_drive.fz".to_string()),
        text: "def main(), do: 0\n".to_string(),
    });

    let outcome = compiler.drive();
    assert!(
        matches!(
            outcome,
            DriveOutcome::TimedOut {
                jobs_ran: 0,
                pending_jobs: 1
            }
        ),
        "compiler.drive() should honor the configured timeout, got: {outcome:?}"
    );
}

fn run_contract(case: ContractCase<'_>) {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let drive_span_id = Rc::new(Cell::new(0));
    let drive_start = Rc::clone(&drive_span_id);
    let drive_outcome = Rc::new(RefCell::new(None));
    let outcome_sink = Rc::clone(&drive_outcome);
    tel.attach_raw_span0_1::<DriveOutcome<Job, super::drive::DependencyKey>, _, _, _>(
        &["fz", "compiler2", "drive"],
        move |_, span_id, _| drive_start.set(span_id),
        move |_, _, _, _, outcome| *outcome_sink.borrow_mut() = Some(outcome.clone()),
        |_, _, _, _| {},
    );
    let submissions = Rc::new(RefCell::new(Vec::<(SourceOwner, usize)>::new()));
    let submission_sink = Rc::clone(&submissions);
    tel.attach_raw_event2::<World, SourceOwner, _>(
        &["fz", "compiler2", "code", "submitted"],
        move |_, _, _, world, code| {
            submission_sink.borrow_mut().push((*code, world.code_text(*code).len()));
        },
    );
    let jobs = JobCapture::new();
    jobs.install(&tel);
    let mut compiler = Compiler2::new(tel);

    let source_owner = compiler.submit_code(CodeSubmission {
        name: Some(case.source_name.to_string()),
        text: case.source_text.to_string(),
    });

    let submitted = submissions.borrow();
    let (submitted_id, submitted_bytes) = *submitted.last().expect("compiler2 submitted event");
    assert_eq!(
        submitted_id, source_owner,
        "{} should report the submitted source owner",
        case.name
    );
    assert_eq!(
        submitted_bytes,
        case.source_text.len(),
        "{} should report the submitted byte length",
        case.name
    );

    assert_eq!(
        jobs.stop_count(Job::IndexCode(source_owner)),
        0,
        "{} should not index before drive runs",
        case.name
    );

    assert!(
        matches!(compiler.drive(), DriveOutcome::Resolved),
        "compiler2 drive should index the submitted code and finish resolved"
    );

    assert!(matches!(*drive_outcome.borrow(), Some(DriveOutcome::Resolved)));
    let indexed_start = jobs.start(Job::IndexCode(source_owner));
    assert_eq!(
        indexed_start.parent_span_id,
        drive_span_id.get(),
        "{} should start indexed work under the drive span",
        case.name
    );
    let indexed_stop = jobs.stop(Job::IndexCode(source_owner));
    assert_eq!(
        indexed_stop.parent_span_id,
        drive_span_id.get(),
        "{} should emit indexed work under the drive span",
        case.name
    );
    assert_eq!(
        capture.count(&["fz", "compiler2", "function", "defined"]),
        0,
        "{} should not define functions without explicit demand",
        case.name
    );

    assert_eq!(
        capture.count(&["fz", "compiler2", "module", "defined"]),
        0,
        "{} should not define modules without explicit demand",
        case.name
    );
    assert_eq!(
        jobs.stop_count(Job::IndexCode(source_owner)),
        1,
        "{} should close exactly one IndexCode job span",
        case.name
    );
    assert_eq!(
        capture.find(&["fz", "compiler2", "module", "defined"]).len(),
        0,
        "{} should not emit module.defined during discovery-only drive",
        case.name
    );
    assert_eq!(
        capture.find(&["fz", "compiler2", "function", "defined"]).len(),
        0,
        "{} should not emit function.defined during discovery-only drive",
        case.name
    );
    assert_eq!(
        submissions.borrow().len(),
        1,
        "{} should emit exactly one Compiler2 submission event",
        case.name
    );
    assert_eq!(
        capture.count(&["fz", "compiler2", "code", "indexed"]),
        0,
        "{} should not emit a separate Compiler2 indexed event",
        case.name
    );
    assert_eq!(
        jobs.stop_count(Job::IndexCode(source_owner)),
        1,
        "{} should close exactly one IndexCode job span",
        case.name
    );
    assert_eq!(
        capture.count(&["fz", "compiler2", "fact", "published"]),
        0,
        "{} should not emit redundant fact.published telemetry",
        case.name
    );

    assert!(
        compiler.demand(Job::ScopeCode(source_owner)),
        "{} should accept an explicit define-code demand after indexing",
        case.name
    );
}

fn assert_native_backend_compile_span(capture: &Capture, context: &str) {
    let starts = |name: &[&str]| {
        capture
            .find(name)
            .into_iter()
            .filter(|event| event.kind == EventKind::SpanStart)
            .collect::<Vec<_>>()
    };
    let stops = |name: &[&str]| {
        capture
            .find(name)
            .into_iter()
            .filter(|event| event.kind == EventKind::SpanStop)
            .collect::<Vec<_>>()
    };

    let boundary_starts = starts(&["fz", "compiler2", "native_backend", "compile"]);
    assert_eq!(
        boundary_starts.len(),
        1,
        "{context}: compiler2 should name the native backend boundary once"
    );
    let boundary = &boundary_starts[0];

    let boundary_stops = stops(&["fz", "compiler2", "native_backend", "compile"]);
    assert_eq!(
        boundary_stops.len(),
        1,
        "{context}: compiler2 native backend span should close once"
    );
    assert_eq!(
        boundary_stops[0].span_id, boundary.span_id,
        "{context}: native backend start/stop should share one span id"
    );

    let codegen_compile = starts(&["fz", "codegen", "compile"]);
    assert_eq!(
        codegen_compile.len(),
        1,
        "{context}: codegen should emit one compile span"
    );
    assert_eq!(
        codegen_compile[0].parent_span_id, boundary.span_id,
        "{context}: codegen compile should nest under the compiler2 native backend boundary"
    );
}

struct NativeEntryCase<'a> {
    name: &'a str,
    source_name: &'a str,
    source_text: String,
    root_name: &'a str,
    expected_halt: i64,
    expected_dbg: Option<&'a str>,
}

#[test]
fn compiler2_compile_root_jit_consumes_native_program() {
    let quicksort = include_str!("../../fixtures2/00020_quicksort_jit_entry.fz").to_string();
    let cases = [
        NativeEntryCase {
            name: "quicksort",
            source_name: "fixtures/quicksort_compiler2_jit.fz",
            source_text: quicksort,
            root_name: "entry",
            expected_halt: 42,
            expected_dbg: Some("[1, 1, 2, 3, 3, 4, 5, 5, 5, 6, 9]"),
        },
        NativeEntryCase {
            name: "enum_reduce",
            source_name: "fixtures/enum_reduce_compiler2_jit.fz",
            source_text: include_str!("../../fixtures2/00010_enum_reduce_main.fz").to_string(),
            root_name: "main",
            expected_halt: 15,
            expected_dbg: None,
        },
        NativeEntryCase {
            name: "variadic_extern",
            source_name: "fixtures/variadic_open_compiler2_jit.fz",
            source_text: include_str!("../../fixtures2/00015_variadic_open_jit.fz").to_string(),
            root_name: "main",
            expected_halt: -1,
            expected_dbg: None,
        },
    ];

    for case in cases {
        let tel = ConfiguredTelemetry::new();
        let capture = Capture::new();
        capture.install(&tel, &[]);
        let dbg = DbgCapture::new();
        let mut compiler = Compiler2::new(tel);
        compiler.set_output(dbg.sink());
        compiler.submit_code(CodeSubmission {
            name: Some(case.source_name.to_string()),
            text: case.source_text,
        });
        let root_id = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: case.root_name.to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });

        let (compiled, entry) = compiler
            .compile_root_jit(root_id)
            .unwrap_or_else(|err| panic!("{} should JIT-compile through NativeProgram: {err}", case.name));
        assert_native_backend_compile_span(&capture, case.name);
        assert_eq!(
            compiled.run_with_output(compiler.telemetry(), &dbg, entry),
            case.expected_halt,
            "{} should preserve the Compiler2-native JIT result",
            case.name
        );
        if let Some(expected_dbg) = case.expected_dbg {
            assert_eq!(
                dbg.lines().first().map(String::as_str),
                Some(expected_dbg),
                "{} should preserve dbg output through the Compiler2 JIT front door",
                case.name
            );
        }
    }
}

#[test]
fn compiler2_compile_root_aot_consumes_native_program() {
    let cases = [
        (
            "quicksort",
            "fixtures/quicksort_compiler2_aot.fz",
            include_str!("../../fixtures/01577_quicksort.fz").to_string(),
            "quicksort_compiler2",
        ),
        (
            "enum_reduce",
            "fixtures/enum_reduce_compiler2_aot.fz",
            include_str!("../../fixtures2/00010_enum_reduce_main.fz").to_string(),
            "enum_reduce_compiler2",
        ),
        (
            "variadic_extern",
            "fixtures/variadic_open_compiler2_aot.fz",
            include_str!("../../fixtures2/00015_variadic_open_jit.fz").to_string(),
            "variadic_open_compiler2",
        ),
    ];

    for (name, source_name, source_text, obj_name) in cases {
        let tel = ConfiguredTelemetry::new();
        let capture = Capture::new();
        capture.install(&tel, &[]);
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some(source_name.to_string()),
            text: source_text,
        });
        let root_id = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });

        let artifact = compiler
            .compile_root_aot(root_id, obj_name)
            .unwrap_or_else(|err| panic!("{name} should AOT-compile through NativeProgram: {err}"));
        assert_native_backend_compile_span(&capture, name);
        assert!(
            !artifact.object.is_empty(),
            "{name} should produce a non-empty AOT object through the Compiler2 front door",
        );
        assert_eq!(
            artifact.main_symbol.as_deref(),
            Some("main"),
            "{name} should preserve the C-callable main symbol through the Compiler2 AOT front door",
        );
    }
}

#[test]
fn compiler2_native_front_doors_jit_and_aot_enum_reduce_through_the_product_path() {
    // enum_reduce exercises a callable boundary (Enum.reduce takes a closure).
    // The JIT and AOT front doors reach the BackendProgram through the same
    // product driver as interp (`build_backend_product`).
    let source = include_str!("../../fixtures2/00010_enum_reduce_main.fz");

    // JIT front door.
    {
        let tel = ConfiguredTelemetry::new();
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("fixtures/enum_reduce_native_front_door_jit.fz".to_string()),
            text: source.to_string(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });
        let (compiled, entry) = compiler
            .compile_root_jit(root)
            .expect("enum_reduce should JIT-compile through the product path");
        assert_eq!(
            compiled.run(compiler.telemetry(), entry),
            15,
            "enum_reduce should preserve its JIT result through the native front door",
        );
    }

    // AOT front door.
    {
        let tel = ConfiguredTelemetry::new();
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("fixtures/enum_reduce_native_front_door_aot.fz".to_string()),
            text: source.to_string(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });
        let artifact = compiler
            .compile_root_aot(root, "enum_reduce_native_front_door")
            .expect("enum_reduce should AOT-compile through the product path");
        assert!(
            !artifact.object.is_empty(),
            "enum_reduce should produce a non-empty AOT object through the native front door",
        );
    }
}

#[test]
fn compiler2_run_root_jit_executes_resources() {
    let _lock = tests_support_lock().lock().unwrap();
    tests_support_dtor_reset();

    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);

    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("fixtures/compiler2_run_root_jit_resource.fz".to_string()),
        text: include_str!("../../fixtures2/00026_make_resource.fz").to_string(),
    });
    let root_id = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });

    compiler
        .run_root_jit(root_id)
        .unwrap_or_else(|error| panic!("resource fixture should run through Compiler2 JIT: {error}"));
    assert_native_backend_compile_span(&capture, "Compiler2 run_root_jit");

    assert_eq!(
        tests_support_dtor_fired(),
        1,
        "Compiler2 JIT run should drain exactly one resource destructor",
    );
    assert_eq!(
        tests_support_dtor_last_payload(),
        42,
        "Compiler2 JIT run should pass the resource payload into the destructor body",
    );
    assert!(
        capture.find(&["fz", "runtime", "dtor_drain_failed"]).is_empty(),
        "Compiler2 JIT run should complete the runtime destructor drain cleanly",
    );
}

/// Overproduction guard: an interp drive demands only `BackendProgram`, so it
/// must never lower a `NativeProgram` no consumer asked for -- the spreadsheet-
/// model rule (produce only what the demander needs). The JIT and AOT front
/// doors demand the exact `NativeProgram(root)` product, so they must still
/// produce it.
///
/// This counts the one telemetry event
/// `lower_native_program` unconditionally emits per successful lowering
/// (`["fz","compiler2","native_program","list_retention"]`) instead of tapping
/// that span.
#[test]
fn compiler2_interp_never_lowers_native_program_while_jit_and_aot_still_do() {
    let source = include_str!("../../fixtures/00181_enum_reduce_operator_ref.fz");

    // Interp front door: BackendProgram only, NativeProgram absent.
    {
        let tel = ConfiguredTelemetry::new();
        let lowered = capture_native_lowerings(&tel);
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("fixtures/interp_never_lowers_native.fz".to_string()),
            text: source.to_string(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });

        compiler
            .run_root_interp(root)
            .unwrap_or_else(|error| panic!("enum_reduce_operator_ref should interp-run: {error}"));

        assert_eq!(
            lowered.get(),
            0,
            "an interp drive must never lower NativeProgram -- interp reads BackendProgram, \
             never NativeProgram, so lowering native off the backend product is pure overproduction",
        );
        assert_eq!(
            compiler.retained_product_generation(root, &super::ProductKey::NativeProgram(root)),
            None
        );
    }

    // JIT front door: NativeProgram still produced, through one explicit demand.
    {
        let tel = ConfiguredTelemetry::new();
        let lowered = capture_native_lowerings(&tel);
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("fixtures/jit_still_lowers_native.fz".to_string()),
            text: source.to_string(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });

        compiler
            .compile_root_jit(root)
            .unwrap_or_else(|error| panic!("enum_reduce_operator_ref should JIT-compile: {error}"));

        assert_eq!(
            lowered.get(),
            1,
            "the JIT front door demands NativeProgram exactly once through compile_root_jit",
        );
        assert_eq!(
            compiler.retained_product_generation(root, &super::ProductKey::NativeProgram(root)),
            Some(1)
        );
    }

    // AOT front door: NativeProgram still produced, through one explicit demand.
    {
        let tel = ConfiguredTelemetry::new();
        let lowered = capture_native_lowerings(&tel);
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("fixtures/aot_still_lowers_native.fz".to_string()),
            text: source.to_string(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });

        compiler
            .compile_root_aot(root, "interp_never_lowers_native_aot")
            .unwrap_or_else(|error| panic!("enum_reduce_operator_ref should AOT-compile: {error}"));

        assert_eq!(
            lowered.get(),
            1,
            "the AOT front door demands NativeProgram exactly once through compile_root_aot",
        );
        assert_eq!(
            compiler.retained_product_generation(root, &super::ProductKey::NativeProgram(root)),
            Some(1)
        );
    }
}

fn capture_native_lowerings(telemetry: &ConfiguredTelemetry) -> Rc<Cell<u64>> {
    let count = Rc::new(Cell::new(0));
    let sink = Rc::clone(&count);
    telemetry.attach_raw_event2::<super::RootId, super::BackendProgram, _>(
        &["fz", "compiler2", "native_program", "list_retention"],
        move |_, _, _, _, _| sink.set(sink.get() + 1),
    );
    count
}

#[derive(Debug, Clone)]
struct JobSpanStart {
    job: Job,
    parent_span_id: u64,
}

#[derive(Debug, Clone)]
struct JobSpanStop {
    job: Job,
    parent_span_id: u64,
}

struct JobCapture {
    starts: Rc<RefCell<Vec<JobSpanStart>>>,
    stops: Rc<RefCell<Vec<JobSpanStop>>>,
}

impl JobCapture {
    fn new() -> Self {
        Self {
            starts: Rc::new(RefCell::new(Vec::new())),
            stops: Rc::new(RefCell::new(Vec::new())),
        }
    }

    fn install(&self, telemetry: &ConfiguredTelemetry) {
        let starts = Rc::clone(&self.starts);
        let stops = Rc::clone(&self.stops);
        let jobs_by_span = Rc::new(RefCell::new(HashMap::default()));
        let started_jobs = Rc::clone(&jobs_by_span);
        let stopped_jobs = Rc::clone(&jobs_by_span);
        telemetry.attach_raw_span2_0::<Job, crate::compiler2::JobStartCause, _, _, _>(
            &["fz", "compiler2", "job"],
            move |_, span_id, parent_span_id, job, _| {
                started_jobs.borrow_mut().insert(span_id, job.clone());
                starts.borrow_mut().push(JobSpanStart {
                    job: job.clone(),
                    parent_span_id,
                });
            },
            move |_, span_id, parent_span_id, _| {
                stops.borrow_mut().push(JobSpanStop {
                    job: stopped_jobs
                        .borrow_mut()
                        .remove(&span_id)
                        .expect("a job span stop must match its start"),
                    parent_span_id,
                });
            },
            |_, _, _, _| {},
        );
    }

    fn start(&self, job: Job) -> JobSpanStart {
        self.starts
            .borrow()
            .iter()
            .find(|start| start.job == job)
            .cloned()
            .unwrap_or_else(|| panic!("job start event for {job:?}"))
    }

    fn stop(&self, job: Job) -> JobSpanStop {
        self.stops
            .borrow()
            .iter()
            .find(|stop| stop.job == job)
            .cloned()
            .unwrap_or_else(|| panic!("job stop event for {job:?}"))
    }

    fn stop_count(&self, job: Job) -> usize {
        self.stops.borrow().iter().filter(|stop| stop.job == job).count()
    }
}

#[test]
fn env_in_function_body_resolves_via_namespace_splice() {
    // A function body that names __ENV__ must compile: just before the body is
    // expanded, __ENV__ is bound in the namespace to the definition env (a map
    // snippet) and the expander splices it in. Without that binding __ENV__ is
    // an unbound variable and the drive cannot resolve.
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("env_body.fz".to_string()),
        text: "def main(), do: __ENV__\n".to_string(),
    });
    let _root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert!(
        matches!(compiler.drive(), DriveOutcome::Resolved),
        "a function body referencing __ENV__ should resolve once __ENV__ is spliced from the namespace"
    );
}

#[test]
fn def_and_defp_bounce_through_definition_macros_and_preserve_visibility() {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let compiler_defines = Rc::new(RefCell::new(Vec::<(super::FunctionId, SourceOwner)>::new()));
    let compiler_defines_sink = Rc::clone(&compiler_defines);
    tel.attach_raw_event3::<super::World, super::FunctionId, super::FunctionSource, _>(
        &["fz", "compiler2", "compiler_service", "define"],
        move |_, _, _, _, function, source| {
            compiler_defines_sink.borrow_mut().push((*function, source.owner));
        },
    );
    let expanded = Rc::new(RefCell::new(Vec::<(super::FunctionId, super::QuotedSourceRoot)>::new()));
    let expanded_sink = Rc::clone(&expanded);
    tel.attach_raw_event3::<super::World, super::FunctionId, super::QuotedSourceRoot, _>(
        &["fz", "compiler2", "macro", "expanded"],
        move |_, _, _, _, function, output| {
            expanded_sink.borrow_mut().push((*function, output.clone()));
        },
    );

    let mut compiler = Compiler2::new(tel);
    let code = compiler.submit_code(CodeSubmission {
        name: Some("def_pipeline.fz".to_string()),
        text: concat!(
            "defmodule Math do\n",
            "  @doc \"increments through the private helper\"\n",
            "  @spec public(integer) :: integer\n",
            "  def public(x), do: private(x)\n",
            "  defp private(x), do: x + 1\n",
            "end\n",
            "defmacro make_answer() do\n",
            "  quote do\n",
            "    def generated(), do: 1\n",
            "  end\n",
            "end\n",
            "make_answer()\n",
            "def main do\n",
            "  Math.public(40) + generated()\n",
            "end\n",
        )
        .to_string(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });

    assert_eq!(
        compiler.run_root_interp(root),
        Ok(42),
        "diagnostics: {:?}",
        diagnostics.events(),
    );

    let code_version = compiler.world().source_version(code).expect("submitted source version");
    let source_map = compiler.source_map();
    let source_map = source_map.borrow();

    let expansion_targets = expanded
        .borrow()
        .iter()
        .filter_map(|(function, output)| {
            let macro_name = compiler.world().function_ref(*function).name();
            let (target, target_version) = definition_target_from_macro_output(output, &source_map)?;
            if matches!(macro_name, "def" | "defp") && target_version == code_version {
                Some((macro_name.to_string(), target))
            } else {
                None
            }
        })
        .fold(HashMap::default(), |mut counts, target| {
            *counts.entry(target).or_insert(0) += 1;
            counts
        });
    assert_eq!(
        expansion_targets,
        HashMap::from_iter([
            (("def".to_string(), "main".to_string()), 1),
            (("def".to_string(), "public".to_string()), 1),
            (("defp".to_string(), "private".to_string()), 1),
        ]),
        "each source definition group should cross exactly one def/defp macro layer; generated/0 arrives as an already-expanded item-macro fragment"
    );
    let defined_names = compiler_defines
        .borrow()
        .iter()
        .filter(|(_, source_owner)| *source_owner == code)
        .map(|(function, _)| compiler.world().function_ref(*function).name().to_string())
        .fold(HashMap::default(), |mut counts, name| {
            *counts.entry(name).or_insert(0) += 1;
            counts
        });
    assert_eq!(
        defined_names,
        HashMap::from_iter([
            ("__entry__".to_string(), 1),
            ("__info__".to_string(), 1),
            ("generated".to_string(), 1),
            ("main".to_string(), 1),
            ("make_answer".to_string(), 1),
            ("private".to_string(), 1),
            ("public".to_string(), 1),
        ]),
        "the compiler-service boundary should publish each grouped definition plus the module's synthesized metadata function and the program entry"
    );

    let math = compiler
        .world_mut()
        .reference_module(crate::modules::identity::ModuleName::parse_dotted("Math").expect("module name"));
    let interface = compiler.world().module_interface(math);
    let public = interface
        .public_function_with_name_arity("public", 1)
        .expect("def must enter the module interface");
    assert!(
        interface.public_function_with_name_arity("private", 1).is_none(),
        "defp must stay callable inside its module without entering the public interface"
    );
    assert_eq!(
        compiler.world().function_definition(public).1.attrs.len(),
        1,
        "function attributes must survive the def macro boundary"
    );
}

#[test]
fn compiler_reports_invalid_contextual_protocol_defs_as_parse_diagnostics() {
    for (name, text, expected) in [
        (
            "protocol_def_body.fz",
            "defprotocol Fold do\n  def reduce(value), do: value\nend\n",
            "cannot have a body",
        ),
        (
            "protocol_def_zero_arity.fz",
            "defprotocol Fold do\n  def reduce()\nend\n",
            "at least one parameter",
        ),
        (
            "protocol_def_guard.fz",
            "defprotocol Fold do\n  def reduce(value) when value != nil\nend\n",
            "cannot have a guard",
        ),
    ] {
        let tel = ConfiguredTelemetry::new();
        let diagnostics = Capture::new();
        diagnostics.install(&tel, &["fz", "diag"]);
        let mut compiler = Compiler2::new(tel);
        let code = compiler.submit_code(CodeSubmission {
            name: Some(name.to_string()),
            text: text.to_string(),
        });

        assert!(matches!(compiler.drive(), DriveOutcome::Fatal { .. }));
        let events = diagnostics.events();
        let diagnostic = events
            .iter()
            .find_map(|event| event.diagnostic.as_ref())
            .expect("frontdoor failure should emit a diagnostic");
        assert_eq!(diagnostic.code, crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION);
        assert!(
            diagnostic.message.contains(expected),
            "{name} diagnostic should contain `{expected}`; got `{}`",
            diagnostic.message
        );
        let start = text.find("def reduce").expect("protocol callback") as u32;
        let end = start + text[start as usize..].find('\n').expect("callback newline") as u32;
        assert_eq!(
            diagnostic.primary.span,
            crate::source::Span::new(
                compiler.world().source_version(code).expect("submitted source version"),
                start,
                end,
            ),
            "{name} diagnostic should retain the callback clause provenance"
        );
    }
}

#[test]
fn compiler_reports_mixed_def_visibility_at_the_conflicting_clause() {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    let source = "def same(0), do: 0\ndefp same(x), do: x\n";
    let code = compiler.submit_code(CodeSubmission {
        name: Some("mixed_def_visibility.fz".to_string()),
        text: source.to_string(),
    });

    assert!(matches!(compiler.drive(), DriveOutcome::Fatal { .. }));
    let events = diagnostics.events();
    let diagnostic = events
        .iter()
        .find_map(|event| event.diagnostic.as_ref())
        .expect("mixed def visibility should emit a diagnostic");
    assert_eq!(diagnostic.code.0, "parse/mixed-function-visibility");
    assert!(
        diagnostic.message.contains("mixes `def` and `defp`"),
        "{}",
        diagnostic.message
    );
    assert_eq!(
        diagnostic.primary.span.source_version,
        compiler.world().source_version(code).expect("submitted source version")
    );
    assert_eq!(
        diagnostic.primary.span.start as usize,
        source.find("defp").expect("conflicting clause")
    );
}

#[test]
fn compiler_rejects_cold_malformed_defs_before_publication() {
    for (name, source, expected) in [
        (
            "bodyless_def.fz",
            "def broken\ndef main(), do: 42\n",
            "must have one `do` body, with only `rescue`, `catch`, `else` or `after` beside it",
        ),
        (
            "extra_def_body_keyword.fz",
            "def broken(), do: 1, nope: 2\ndef main(), do: 42\n",
            "must have one `do` body, with only `rescue`, `catch`, `else` or `after` beside it",
        ),
        (
            "literal_def_head.fz",
            "def 1, do: 1\ndef main(), do: 42\n",
            "invalid `def` function head",
        ),
        (
            "special_form_def_head.fz",
            "def left = right, do: left\ndef main(), do: 42\n",
            "invalid `def` function head",
        ),
    ] {
        let tel = ConfiguredTelemetry::new();
        let diagnostics = Capture::new();
        diagnostics.install(&tel, &["fz", "diag"]);
        let mut compiler = Compiler2::new(tel);
        let code = compiler.submit_code(CodeSubmission {
            name: Some(name.to_string()),
            text: source.to_string(),
        });

        assert!(matches!(compiler.drive(), DriveOutcome::Fatal { .. }));
        let events = diagnostics.events();
        let diagnostic = events
            .iter()
            .find_map(|event| event.diagnostic.as_ref())
            .expect("malformed cold def should emit a diagnostic");
        assert_eq!(
            diagnostic.code,
            crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
            "{name}: {}",
            diagnostic.message
        );
        assert!(diagnostic.message.contains(expected), "{name}: {}", diagnostic.message);
        assert_eq!(
            diagnostic.primary.span.source_version,
            compiler.world().source_version(code).expect("submitted source version")
        );
        assert_eq!(diagnostic.primary.span.start, 0);
    }
}

#[test]
fn compiler_accepts_bodyless_def_only_as_a_valid_protocol_callback() {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("protocol_def_callback.fz".to_string()),
        text: concat!(
            "defprotocol Identity do\n",
            "  def value(item)\n",
            "end\n",
            "defimpl Identity, for: List do\n",
            "  def value(_item), do: 41\n",
            "end\n",
            "def main(), do: Identity.value([])\n",
        )
        .to_string(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });

    assert_eq!(compiler.run_root_interp(root), Ok(41), "{:?}", diagnostics.events());
}

fn definition_target_from_macro_output(
    output: &super::QuotedSourceRoot,
    sources: &SourceMap,
) -> Option<(String, SourceVersion)> {
    let define = output.cursor().ast_node(sources).ok()??;
    let source = define.tail.list_items().ok()?.into_iter().next()?;
    let clause = if source.root().value_kind() == fz_runtime::any_value::ValueKind::LIST {
        source.list_items().ok()?.into_iter().find(|item| {
            item.ast_node(sources)
                .ok()
                .flatten()
                .and_then(|node| node.head.atom_name().ok())
                .is_some_and(|head| !head.starts_with('@'))
        })?
    } else {
        source
    };
    let definition = clause.ast_node(sources).ok()??;
    let mut head = definition.tail.list_items().ok()?.into_iter().next()?;
    if let Some(guard) = head.ast_node(sources).ok()?
        && guard.head.atom_name().ok()?.as_str() == "when"
    {
        head = guard.tail.list_items().ok()?.into_iter().next()?;
    }
    let name = match head.ast_node(sources).ok()? {
        Some(call) => call.head.atom_name().ok(),
        None => head.atom_name().ok(),
    }?;
    Some((name.to_string(), definition.span?.source_version))
}

#[test]
fn def_replacement_preserves_environments_lambda_identity_and_retracts_old_edges() {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("def_identity_first.fz".to_string()),
        text: concat!(
            "def old_value(), do: 40\n",
            "def new_value(), do: 41\n",
            "defmacro caller_is_main() do\n",
            "  quote do: unquote(__CALLER__.function) == {:main, 0}\n",
            "end\n",
            "defmacro plus_one(value) do\n",
            "  quote do: unquote(value) + 1\n",
            "end\n",
            "def main do\n",
            "  __ENV__.function == {:main, 0} || raise(\"definition env\")\n",
            "  caller_is_main() || raise(\"caller env\")\n",
            "  run = fn () -> plus_one(old_value()) end\n",
            "  run.()\n",
            "end\n",
        )
        .to_string(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(41), "{:?}", diagnostics.events());

    let main = compiler.root_function(root);
    let old_value = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "old_value", 0);
    let new_value = compiler
        .world_mut()
        .reference_function(super::ModuleId::GLOBAL, "new_value", 0);
    let generated_before = compiler
        .world()
        .job_outputs(&Job::LowerFunction(main))
        .into_iter()
        .find_map(|fact| match fact {
            super::FactKey::FunctionDefined(function) if function != main => Some(function),
            _ => None,
        })
        .expect("main lowering should publish its lambda definition");
    let before = compiler.retained_backend_program(root);
    assert!(
        before
            .executables()
            .iter()
            .any(|body| body.key.activation.function == old_value)
    );
    assert!(
        before
            .executables()
            .iter()
            .any(|body| body.key.activation.function == generated_before)
    );
    assert!(
        before
            .executables()
            .iter()
            .all(|body| body.key.activation.function != new_value)
    );

    compiler.submit_code(CodeSubmission {
        name: Some("def_identity_replacement.fz".to_string()),
        text: concat!(
            "def old_value(), do: 40\n",
            "def new_value(), do: 41\n",
            "defmacro caller_is_main() do\n",
            "  quote do: unquote(__CALLER__.function) == {:main, 0}\n",
            "end\n",
            "defmacro plus_one(value) do\n",
            "  quote do: unquote(value) + 1\n",
            "end\n",
            "def main do\n",
            "  __ENV__.function == {:main, 0} || raise(\"definition env\")\n",
            "  caller_is_main() || raise(\"caller env\")\n",
            "  run = fn () -> plus_one(new_value()) end\n",
            "  run.()\n",
            "end\n",
        )
        .to_string(),
    });
    assert_eq!(
        compiler.run_root_interp(root),
        Ok(42),
        "the replacement should preserve env and body-macro semantics: {:?}",
        diagnostics.events()
    );
    let generated_after = compiler
        .world()
        .job_outputs(&Job::LowerFunction(main))
        .into_iter()
        .find_map(|fact| match fact {
            super::FactKey::FunctionDefined(function) if function != main => Some(function),
            _ => None,
        })
        .expect("replacement lowering should publish its lambda definition");
    assert_eq!(
        generated_after, generated_before,
        "the same lambda occurrence in the same def must keep its generated function identity"
    );
    let after = compiler.retained_backend_program(root);
    assert!(
        after
            .executables()
            .iter()
            .all(|body| body.key.activation.function != old_value),
        "replacing the closure callee must withdraw the old semantic edge and backend member"
    );
    assert!(
        after
            .executables()
            .iter()
            .any(|body| body.key.activation.function == new_value),
        "the replacement closure must publish its new semantic edge"
    );
    assert!(
        after
            .executables()
            .iter()
            .any(|body| body.key.activation.function == generated_before),
        "the stable lambda identity must remain reachable after replacement"
    );
}

#[test]
fn compiler2_macro_ignoring_caller_runs_with_elided_caller_lane() {
    // A macro whose body never uses __CALLER__ leaves that input Nothing-shaped,
    // so the executable carries no runtime lane for it. The macro caller
    // (run_macro_on_source) must honor that elision from the executable's lane
    // layout rather than pass a fixed [__CALLER__, args] ABI; otherwise the entry
    // is handed one lane too many ("expected 1 runtime lane(s), got 2").
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("macro_caller_elision.fz".to_string()),
        text: "defmacro inc(x) do\n  quote do: unquote(x) + 1\nend\n\ndef main(), do: inc(41)\n".to_string(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    assert_eq!(
        compiler
            .run_root_interp(root)
            .expect("a macro ignoring __CALLER__ should expand and run"),
        42,
        "inc(41) should evaluate to 42 with the unused __CALLER__ lane elided",
    );
}

/// Compiles `source` for its backend product and reports how many of the
/// function sources the scope walks published were expanded, against how many
/// were published at all. Scoping a definition publishes its source; expanding
/// it is the first step that costs body work, and only a reached function pays
/// it.
fn drive_and_count_expanded_against_scoped_sources(name: &str, source: &str) -> (usize, usize) {
    let tel = ConfiguredTelemetry::new();
    let scoped = Rc::new(RefCell::new(HashSet::<super::FunctionId>::default()));
    let scope_sink = Rc::clone(&scoped);
    tel.attach_raw_event3::<super::World, super::FunctionId, super::FunctionSource, _>(
        &["fz", "compiler2", "compiler_service", "define"],
        move |_, _, _, _, function, _| {
            scope_sink.borrow_mut().insert(*function);
        },
    );

    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some(name.to_string()),
        text: source.to_string(),
    });
    let root = compiler.submit_root(super::RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: super::ExecutableNeed::Value,
    });
    compiler
        .drive_root_backend_work_starts(root)
        .unwrap_or_else(|error| panic!("{name} should drive to its backend product: {error}"));
    assert!(
        !compiler.retained_backend_program(root).executables().is_empty(),
        "{name} should settle a backend product with executable functions",
    );

    let scoped = scoped.borrow();
    let scoped_count = scoped.len();
    let expanded = scoped
        .iter()
        .filter(|&&id| compiler.world().has_fact(&super::FactKey::ExpandedFunctionSource(id)))
        .count();

    (expanded, scoped_count)
}

#[test]
fn quicksort_compiles_through_definition_macros() {
    let source = include_str!("../../fixtures/01577_quicksort.fz");
    let (expanded, scoped) = drive_and_count_expanded_against_scoped_sources("quicksort_def_surface.fz", source);

    assert!(expanded > 0, "the def surface must expand reached quicksort functions");
    assert!(
        expanded < scoped,
        "the def surface must leave cold runtime definitions unexpanded: expanded={expanded}, scoped={scoped}"
    );
}

/// Scoping is eager about a definition's source and lazy about its body: a
/// function nothing reaches is published and then left alone.
#[test]
fn unreached_function_bodies_are_never_expanded() {
    for (name, source) in [
        (
            "quicksort_plus_foo.fz",
            include_str!("../../fixtures2/00001_quicksort_plus_foo.fz"),
        ),
        (
            "make_resource.fz",
            include_str!("../../fixtures2/00026_make_resource.fz"),
        ),
        (
            "enum_reduce_operator_ref.fz",
            include_str!("../../fixtures/00181_enum_reduce_operator_ref.fz"),
        ),
    ] {
        let (expanded, scoped) = drive_and_count_expanded_against_scoped_sources(name, source);
        assert!(expanded > 0, "{name} should expand at least one function body");
        assert!(
            expanded < scoped,
            "{name} should leave unreached function bodies unexpanded: expanded={expanded}, scoped={scoped}",
        );
    }
}

/// A compiler kept across edits answers each edit as a compiler given only
/// the edited program does. Here a callback's target is edited twice under
/// one caller: first to a value that changes which branch the caller takes,
/// then to a body that violates a @spec. The retained run must reach the same
/// answer, the same outcome and the same diagnostics as a fresh one, and must
/// not panic while relowering the callback's caller.
#[test]
fn a_retained_compiler_answers_each_edit_of_a_callbacks_target_as_a_fresh_one() {
    let original =
        "def value(x), do: x\ndef visit(f), do: f.(1)\ndef main(), do: if is_atom(visit(&value/1)), do: 11, else: 22\n";
    let edits = ["def value(_x), do: :changed\n", "def value(_x), do: map_size(1)\n"];

    let mut retained = DiagnosedCompiler::new(original);
    assert_eq!(retained.run(), Ok(22));
    for edit in edits {
        retained.edit(edit);
        let mut fresh = DiagnosedCompiler::new(&original.replacen("def value(x), do: x\n", edit, 1));
        let (answer, fresh_answer) = (retained.run(), fresh.run());
        assert_eq!(
            answer.is_ok(),
            fresh_answer.is_ok(),
            "after `{edit}` the retained run is {answer:?} and the fresh one {fresh_answer:?}"
        );
        assert_eq!(answer.ok(), fresh_answer.ok(), "after `{edit}`");
        assert_eq!(retained.codes(), fresh.codes(), "after `{edit}` the two report alike");
    }
}

/// A compiler rooted at `main/0` of one source, with its diagnostics captured.
struct DiagnosedCompiler {
    compiler: Compiler2<ConfiguredTelemetry>,
    diagnostics: Capture,
    root: super::RootId,
}

impl DiagnosedCompiler {
    fn new(source: &str) -> Self {
        let telemetry = ConfiguredTelemetry::new();
        let diagnostics = Capture::new();
        diagnostics.install(&telemetry, &["fz", "diag"]);
        let mut compiler = Compiler2::new(telemetry);
        compiler.submit_code(CodeSubmission {
            name: Some("callback.fz".into()),
            text: source.into(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });
        Self {
            compiler,
            diagnostics,
            root,
        }
    }

    fn edit(&mut self, source: &str) {
        self.compiler.submit_code(CodeSubmission {
            name: Some("edit.fz".into()),
            text: source.into(),
        });
    }

    fn run(&mut self) -> Result<i64, super::RunFailure> {
        self.diagnostics.clear();
        self.compiler.run_root_interp(self.root)
    }

    /// The codes of the diagnostics the last run reported.
    fn codes(&self) -> Vec<String> {
        self.diagnostics
            .events()
            .iter()
            .filter_map(|event| event.diagnostic.as_ref().map(|diagnostic| diagnostic.code.to_string()))
            .collect()
    }
}
