use super::super::drive::Job;
use super::super::drive_harness::{Drive, Settled, module_function_id, module_name};
use super::super::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission, RunFailure};
use crate::dispatch_matrix::pattern::LastResort;
use crate::telemetry::{Capture, ConfiguredTelemetry};

fn run(source_name: &str, source: &str) -> (Result<i64, RunFailure>, Capture) {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some(source_name.to_string()),
        text: source.to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    (compiler.run_root_interp(root), diagnostics)
}

#[test]
fn quote_uses_raw_two_tuples_and_ast_nodes_for_every_other_tuple_arity() {
    let (result, diagnostics) = run(
        "quoted_tuple_arities.fz",
        concat!(
            "defmacro tuple_shapes() do\n",
            "  zero = quote do: {}\n",
            "  one = quote do: {:one}\n",
            "  two = quote do: {:one, :two}\n",
            "  three = quote do: {:one, :two, :three}\n",
            "  case {zero, one, two, three} do\n",
            "    {{:\"{}\", _, []}, {:\"{}\", _, [:one]}, {:one, :two}, {:\"{}\", _, [:one, :two, :three]}} -> quote do: identity(42)\n",
            "    _ -> quote do: identity(0)\n",
            "  end\n",
            "end\n",
            "def identity(value), do: value\n",
            "def main(), do: tuple_shapes()\n",
        ),
    );

    assert_eq!(result, Ok(42), "diagnostics: {:?}", diagnostics.events());
}

#[test]
fn quote_preserves_keyword_tuples_in_a_generated_function_definition() {
    let (result, diagnostics) = run(
        "quoted_generated_definition.fz",
        concat!(
            "defmacro make_answer() do\n",
            "  do_clause = quote do: {:do, 42}\n",
            "  source = {:def, [], [{:answer, [], []}, [do_clause]]}\n",
            "  quote do\n",
            "    Fz.Compiler.define(unquote(source), unquote(__CALLER__))\n",
            "  end\n",
            "end\n",
            "make_answer()\n",
            "def main(), do: answer()\n",
        ),
    );

    assert_eq!(
        result,
        Ok(42),
        "the quoted `[do: 42]` must contain a raw two-tuple so the generated function remains valid source; diagnostics: {:?}",
        diagnostics.events(),
    );
}

/// The atom literals a function's settled return type admits.
fn settled_return_atoms(settled: &Settled, name: &str) -> Vec<String> {
    let function = settled.function(name, 0);
    let return_ty = settled
        .return_types()
        .last_for_function(settled.root(), function)
        .return_ty;
    settled.compiler().types_for_test().atom_literals(&return_ty)
}

/// `alias Foo.Bar, as: B` makes `B` stand for the module it names, so its
/// value's type is exactly the singleton atom of that module's full name.
#[test]
fn an_alias_in_value_position_is_the_singleton_atom_of_its_target() {
    let settled = Drive::fixture(696).settle();
    assert_eq!(
        settled_return_atoms(&settled, "aliased"),
        vec!["Elixir.Foo.Bar".to_string()]
    );
}

/// A name no module defines is still its own atom, and naming it is not a
/// reason to define, or even ask about, a module of that name.
#[test]
fn a_name_no_module_defines_is_its_atom_and_starts_no_module_work() {
    let settled = Drive::fixture(700).settle();
    assert_eq!(
        settled_return_atoms(&settled, "never"),
        vec!["Elixir.Nope.Never".to_string()]
    );

    let never = module_name("Nope.Never");
    let world = settled.world();
    let module_work = settled.outputs().stops_matching(|job| match job {
        Job::DefineModule(module) | Job::DefineModuleInterface(module) => world.module_name(*module) == Some(&never),
        _ => false,
    });
    assert!(
        module_work.is_empty(),
        "no module job runs for Nope.Never: {module_work:?}"
    );
}

/// What a function's lowered body says about its `try`s: the nesting is
/// readable from the entries alone.
struct TryShape {
    tries: usize,
    handlers: usize,
    pops: usize,
    reraising_dispatches: usize,
    atom_consts: crate::fast_hash::HashMap<String, usize>,
}

fn try_shape(fixture: u32, name: &str, arity: u64) -> TryShape {
    use super::super::body::{ControlEntryOrigin, LoweredBody, LoweredStep, LoweredTail};
    let settled = Drive::fixture(fixture).settle();
    let function = module_function_id(settled.functions(), "Main", name, arity);
    let body = settled.world().lowered_body(function);
    let LoweredBody::Clauses { entries, .. } = &*body;
    let mut shape = TryShape {
        tries: 0,
        handlers: 0,
        pops: 0,
        reraising_dispatches: 0,
        atom_consts: Default::default(),
    };
    for entry in entries {
        shape.tries += usize::from(matches!(entry.tail, LoweredTail::Try { .. }));
        if entry.origin == ControlEntryOrigin::Handler {
            shape.handlers += 1;
        }
        if let LoweredTail::Dispatch { dispatch, .. } = &entry.tail {
            shape.reraising_dispatches +=
                usize::from(dispatch.plan.last_resort == Some(LastResort::reraise()) && dispatch.miss_entry.is_none());
        }
        for step in &entry.steps {
            match step {
                LoweredStep::PopHandler => shape.pops += 1,
                LoweredStep::Const {
                    literal: crate::literal_term::LiteralTerm::Ground(crate::ground_value::GroundValue::Atom(atom)),
                    ..
                } => *shape.atom_consts.entry(atom.clone()).or_default() += 1,
                _ => {}
            }
        }
    }
    shape
}

/// `after` alone is one handler whose only job is to run the after body and
/// re-raise: the after body is lowered once on the success path, right after
/// the pop, and once in the handler.
#[test]
fn an_after_is_one_handler_that_runs_the_after_body_and_re_raises() {
    let shape = try_shape(832, "main", 0);
    assert_eq!((shape.tries, shape.handlers, shape.pops), (1, 1, 1));
    assert_eq!(
        shape.reraising_dispatches, 1,
        "the handler ends in a dispatch whose last resort is the re-raise, with no miss entry"
    );
    assert_eq!(
        shape.atom_consts["after_value"], 2,
        "the after body appears on both ways out"
    );
    assert_eq!(shape.atom_consts["body_value"], 1, "the body is lowered once");
}

/// `rescue` and `after` together are two nested tries, `after` outermost: two
/// handlers, two pops, and still one after body on each way out.
#[test]
fn rescue_with_after_is_two_nested_tries() {
    let shape = try_shape(803, "attempt", 1);
    assert_eq!((shape.tries, shape.handlers, shape.pops), (2, 2, 2));
    assert_eq!(shape.atom_consts["after"], 2);
    assert_eq!(
        shape.reraising_dispatches, 2,
        "each handler's miss is the re-raise: the rescue's clauses and the after's none"
    );
}

/// `else` adds no handler of its own: it is a case on the body's value inside
/// the rescue's try, after its pop.
#[test]
fn else_with_rescue_adds_a_case_after_the_pop_and_no_handler() {
    use super::super::body::{LoweredBody, LoweredStep, LoweredTail};
    let shape = try_shape(802, "main", 0);
    assert_eq!((shape.tries, shape.handlers, shape.pops), (1, 1, 1));

    let settled = Drive::fixture(802).settle();
    let body = settled
        .world()
        .lowered_body(module_function_id(settled.functions(), "Main", "main", 0));
    let LoweredBody::Clauses { entries, .. } = &*body;
    let protected = entries
        .iter()
        .find(|entry| {
            entry.steps.iter().any(|step| matches!(step, LoweredStep::PopHandler))
                && matches!(entry.tail, LoweredTail::Dispatch { .. })
        })
        .expect("the pop is followed by the else case in the try body");
    assert!(
        matches!(protected.steps.last(), Some(LoweredStep::PopHandler)),
        "nothing of the else case runs before the handler is popped"
    );
}

/// A `try` with only `else` protects nothing: it is a case with no handler.
#[test]
fn else_alone_is_a_case_with_no_handler() {
    let shape = try_shape(838, "main", 0);
    assert_eq!((shape.tries, shape.handlers, shape.pops), (0, 0, 0));
}

/// An outcome edge carries what its target reads: of the four arms of
/// fixture 01704's `case`, only the one whose body reads its binding hands
/// the arm an argument. A name nothing reads, and one only a guard reads,
/// travel nowhere, since the dispatch reads the guard's subject itself.
#[test]
fn a_case_arm_is_handed_only_the_bindings_its_body_reads() {
    use super::super::body::{LoweredBody, LoweredTail};
    let settled = Drive::fixture(1704).settle();
    let body = settled
        .world()
        .lowered_body(module_function_id(settled.functions(), "Main", "pick", 1));
    let LoweredBody::Clauses { entries, .. } = &*body;
    let handed: Vec<usize> = entries
        .iter()
        .filter(|entry| matches!(entry.tail, LoweredTail::Dispatch { .. }))
        .flat_map(|entry| entry.tail.outcome_edges())
        .map(|edge| edge.arguments.len())
        .collect();
    assert_eq!(handed, vec![0, 0, 1, 0]);
    for entry in entries {
        for edge in entry.tail.outcome_edges() {
            assert_eq!(
                entries[edge.target.as_u32() as usize].params.len(),
                edge.arguments.len(),
                "the arm's parameters are exactly the arguments its edge hands"
            );
        }
    }
}

/// The values a ground constant of `atom` defines in a lowered body, as the
/// entry and step that define each.
fn atom_const_sites(
    entries: &[super::super::body::LoweredEntry],
    atom: &str,
) -> Vec<(usize, super::super::body::ValueId)> {
    use super::super::body::LoweredStep;
    use crate::ground_value::GroundValue;
    use crate::literal_term::LiteralTerm;
    entries
        .iter()
        .enumerate()
        .flat_map(|(index, entry)| {
            entry.steps.iter().filter_map(move |step| match step {
                LoweredStep::Const {
                    value,
                    literal: LiteralTerm::Ground(GroundValue::Atom(name)),
                } if name == atom => Some((index, *value)),
                _ => None,
            })
        })
        .collect()
}

/// A constant built before a call and read only after it is computed by the
/// code that resumes after the call, so the continuation entry captures
/// nothing for it.
#[test]
fn a_constant_read_only_after_a_call_is_not_a_capture_of_the_continuation() {
    use super::super::body::{ControlEntryOrigin, LoweredBody};
    let settled = Drive::source(
        "constant_after_call.fz",
        "def id(x), do: x\ndef main(), do: {:tag, id(1)}\n",
    )
    .settle();
    let body = settled.world().lowered_body(settled.function("main", 0));
    let LoweredBody::Clauses { entries, .. } = &*body;
    let sites = atom_const_sites(entries, "tag");
    let [(site, value)] = sites[..] else {
        panic!("the constant is defined once: {sites:?}")
    };
    assert!(
        matches!(entries[site].origin, ControlEntryOrigin::DeliveredResume { .. }),
        "the constant is defined by the entry that resumes after the call"
    );
    assert!(
        entries.iter().all(|entry| !entry.captures.contains(&value)),
        "no entry captures the constant"
    );
}

/// A constant the call itself reads must exist before the call, and the code
/// after the call that reads it again captures that one definition.
#[test]
fn a_constant_read_before_and_after_a_call_keeps_its_one_definition_and_is_captured() {
    use super::super::body::{ControlEntryOrigin, LoweredBody};
    let settled = Drive::source(
        "constant_around_call.fz",
        "def id(x), do: x\ndef main() do\n  tag = :tag\n  {tag, id(tag)}\nend\n",
    )
    .settle();
    let body = settled.world().lowered_body(settled.function("main", 0));
    let LoweredBody::Clauses { entries, .. } = &*body;
    let sites = atom_const_sites(entries, "tag");
    let [(site, value)] = sites[..] else {
        panic!("the constant is defined once: {sites:?}")
    };
    assert!(
        !matches!(entries[site].origin, ControlEntryOrigin::DeliveredResume { .. }),
        "the constant is defined before the call"
    );
    assert!(
        entries.iter().any(
            |entry| matches!(entry.origin, ControlEntryOrigin::DeliveredResume { .. })
                && entry.captures.contains(&value)
        ),
        "the entry after the call captures it"
    );
}

/// Lowers `def f(x)` whose body is `steps`, then `x`, on a thread with the
/// stack Rust gives a spawned thread, demanding nothing but `f`'s lowered
/// body. Answers how many entries the body lowered to.
fn lowered_entries_on_a_small_stack(steps: String) -> usize {
    use super::super::drive::{ExecutionContext, FactKey};
    use super::super::identity::ModuleId;
    use super::super::{WorkStartReason, World, pull::ProductSessions};
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            let tel = ConfiguredTelemetry::new();
            let mut world = World::new();
            let mut sessions = ProductSessions::default();
            world.submit_code(
                Some("long_body.fz".to_string()),
                format!("def f(x) do\n{steps}    x\nend\n"),
            );
            let f = world.reference_function(ModuleId::GLOBAL, "f", 1);
            // The lowered body's producer waits on the facts it is gated on;
            // each drive lands one more of them, as the macro door's loop does.
            loop {
                if let Some(body) = world.lowered_body_if_defined(f) {
                    let super::super::body::LoweredBody::Clauses { entries, .. } = &*body;
                    return entries.len();
                }
                let demanded = world.demand_fact_producer(&FactKey::LoweredBody(f), WorkStartReason::Ignition);
                let outcome = ExecutionContext::drive_standalone(&mut world, &tel, &mut sessions, None);
                assert!(
                    matches!(outcome, fz_engine::DriveOutcome::Resolved) && demanded > 0,
                    "f's lowered body should land: {outcome:?}"
                );
            }
        })
        .expect("spawn the lowering's thread")
        .join()
        .expect("lowering finishes on its thread's stack")
}

/// Each call's return resumes the rest of the body in a new entry, so a
/// body of ten thousand calls in a row lowers to a chain of ten thousand
/// entries: the clause's own, then one after each call but the last, whose
/// value is the body's. The planner takes that chain in a loop, so the
/// body's length does not deepen its stack.
#[test]
fn a_body_of_ten_thousand_calls_in_a_row_lowers_on_a_small_stack() {
    let steps = (1..=10_000).map(|i| format!("    x = x + {i}\n")).collect::<String>();
    assert_eq!(lowered_entries_on_a_small_stack(steps), 10_000);
}
