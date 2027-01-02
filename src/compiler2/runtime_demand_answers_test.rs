//! A runtime-demand answer is published once, when everything it depends on
//! is known, and no run is ever wasted on an answer that later moves.
//!
//! Runtime demand flows both ways through a call. The caller decides how much
//! of the callee's result it needs (down), and the callee decides how much of
//! each argument it needs (up). One `DeriveRuntimeDemand` job per executable
//! computes both, so on a chain `main -> f -> g -> h` each caller runs once to
//! send its demand down and once more when its callee's argument demand comes
//! back up, and the leaf runs once:
//!
//! | program               | by hand                   |
//! |-----------------------|---------------------------|
//! | `main -> g`           | main 2, g 1         = 3   |
//! | `main -> g -> h`      | main 2, g 2, h 1    = 5   |
//! | `main -> f -> g -> h` | main 2, f 2, g 2, h 1 = 7 |
//! | `main: k(h(1))`       | main 3, k 1, h 1    = 5   |
//!
//! In `k(h(1))` the demand sent down to `h` is however much `k` needs of its
//! argument, so it waits for `k`'s answer: a downward answer can depend on an
//! upward one, and the rule is per answer, not per direction.
//!
//! A run that is still waiting publishes what it knows of its own upward
//! answer, marking what it does not know yet. Only a partner in a cycle reads
//! that; everyone else waits until the answer is concluded. So the measure of
//! waste is a *shift wake*: a run caused by a change to something the job
//! already consumed. Acyclic programs have none, and their demand facts
//! settle as they are published, never at the drain.
//!
//! Every count below adds the one run of the `def/1` macro root's own
//! executable, which every program compiles first; programs that use Kernel
//! arithmetic also compile the `defp/1` root.

use std::cell::RefCell;
use std::rc::Rc;

use super::drive::DependencyKey;
use super::identity::RootId;
use super::world::{JobCompletion, World};
use super::{CodeSubmission, Compiler2, ExecutableNeed, FactKey, Job, JobRetirement, RetirementGround, RootSubmission};
use crate::telemetry::ConfiguredTelemetry;
use fz_engine::AppliedStep;

#[derive(Default)]
struct DemandWork {
    runs: usize,
    shift_wakes: usize,
    settled_at_drain: Vec<String>,
}

fn is_runtime_demand_fact(fact: &DependencyKey) -> bool {
    matches!(
        fact,
        DependencyKey::Fact(
            FactKey::RuntimeDemand(_) | FactKey::RuntimeDemandInputs(_) | FactKey::RuntimeDemandInput(_)
        )
    )
}

fn count_shift_wakes(work: &mut DemandWork, step: &AppliedStep<Job, DependencyKey>) {
    work.shift_wakes += step
        .wakes
        .iter()
        .filter(|wake| wake.shift && matches!(wake.job, Job::DeriveRuntimeDemand(_)))
        .count();
}

fn runtime_demand_work(source: &str, expected: i64) -> DemandWork {
    let tel = ConfiguredTelemetry::new();
    let work: Rc<RefCell<DemandWork>> = Rc::default();
    let observed = Rc::clone(&work);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _world, completion| {
            let mut work = observed.borrow_mut();
            if matches!(completion.job, Job::DeriveRuntimeDemand(_)) {
                work.runs += 1;
            }
            count_shift_wakes(&mut work, &completion.step);
        },
    );
    let observed = Rc::clone(&work);
    tel.attach_raw_event1::<AppliedStep<Job, DependencyKey>, _>(
        &["fz", "compiler2", "work_graph", "quiesced"],
        move |_, _, _, step| {
            let mut work = observed.borrow_mut();
            count_shift_wakes(&mut work, step);
            work.settled_at_drain.extend(
                step.changed
                    .iter()
                    .filter(|change| is_runtime_demand_fact(&change.key) && change.new_settled && !change.old_settled)
                    .map(|change| format!("{:?}", change.key)),
            );
        },
    );

    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("runtime_demand_answers.fz".to_string()),
        text: source.to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let result = compiler
        .run_root_interp(root)
        .expect("the program should compile and run");
    assert_eq!(result, expected);
    std::mem::take(&mut *work.borrow_mut())
}

fn assert_acyclic_answers_settle_as_published(source: &str, expected: i64, expected_runs: usize) {
    let work = runtime_demand_work(source, expected);
    assert_eq!(
        (work.runs, work.shift_wakes),
        (expected_runs, 0),
        "expected {expected_runs} DeriveRuntimeDemand runs and no shift wakes"
    );
    assert!(
        work.settled_at_drain.is_empty(),
        "an acyclic program's demand facts settle as they are published, not at the drain: {:#?}",
        work.settled_at_drain,
    );
}

#[test]
fn a_single_call_sends_demand_down_then_reads_it_back_up() {
    assert_acyclic_answers_settle_as_published("def g(x), do: x\ndef main(), do: g(1)\n", 1, 3 + 1);
}

#[test]
fn a_three_level_chain_derives_each_answer_once() {
    assert_acyclic_answers_settle_as_published("def h(x), do: x\ndef g(x), do: h(x)\ndef main(), do: g(1)\n", 1, 5 + 1);
}

#[test]
fn a_four_level_chain_derives_each_answer_once() {
    assert_acyclic_answers_settle_as_published(
        "def h(x), do: x\ndef g(x), do: h(x)\ndef f(x), do: g(x)\ndef main(), do: f(1)\n",
        1,
        7 + 1,
    );
}

#[test]
fn demand_sent_down_waits_for_the_consumer_of_the_result() {
    assert_acyclic_answers_settle_as_published("def h(x), do: x\ndef k(y), do: y\ndef main(), do: k(h(1))\n", 1, 5 + 1);
}

/// `f` matches `n` against `0`, so it needs all of `n` whatever `g` says: an
/// integer cannot be needed more than whole. Its answer is earned before
/// anyone else answers, `g` reads it as `f`'s partner, and the demand `f`
/// sends into Kernel arithmetic for `n - 1` is sent once, already final.
/// By hand: main 2, f 3, g 1, and the arithmetic chain 3, plus both roots.
#[test]
fn a_recursive_pair_sends_demand_out_of_the_cycle_once() {
    let work = runtime_demand_work(
        "def f(0), do: 0\ndef f(n), do: g(n - 1)\ndef g(n), do: f(n)\ndef main(), do: f(3)\n",
        0,
    );
    // This harness roots `main` with no handler for an uncaught raise, so the arithmetic extern's
    // contract, which reads the struct of the exception it raises, is what defines that struct here:
    // five demand derivations run while the contract waits for it: `defexception` twice and
    // `declares_message?` three times, which is keyed at an unknown tail as well as a proper one.
    // A program run by `fz2` defines the struct for the banner.
    assert_eq!((work.runs, work.shift_wakes), (17, 0));
}

/// A cycle made of closure calls, which the static call graph cannot see:
/// `step` calls the lambda it was given, and the lambda calls `step`. The
/// lambda passes both of its arguments straight to `step`, so the first
/// answer it can give says nothing about them, and `step`'s second arrow
/// climbs once when the real answer arrives.
/// By hand: main 2, step 2 + 2 (two arrows), lambda 2, plus the root.
#[test]
fn a_closure_cycle_climbs_once() {
    let work = runtime_demand_work(
        "def step(k, []), do: 0\ndef step(k, [_ | t]), do: k.(k, t)\ndef main(), do: step(fn(kk, m) -> step(kk, m) end, [1, 2])\n",
        0,
    );
    assert_eq!((work.runs, work.shift_wakes), (9, 1));
}

/// `acc` is passed back to `loop` and nothing else, so its demand is
/// `acc = acc`: never needed. `loop` works out its own upward answer before
/// the demand it sends down, so the arithmetic for `n - 1` is asked once, for
/// all of its result.
/// By hand: main 2, loop 2, and the arithmetic chain 3, plus both roots.
#[test]
fn a_self_call_sends_demand_down_from_its_own_answer() {
    let work = runtime_demand_work(
        "def loop(acc, 0), do: 0\ndef loop(acc, n), do: loop(acc, n - 1)\ndef main(), do: loop(1, 3)\n",
        0,
    );
    // This harness roots `main` with no handler for an uncaught raise, so the arithmetic extern's
    // contract, which reads the struct of the exception it raises, is what defines that struct here:
    // five demand derivations run while the contract waits for it: `defexception` twice and
    // `declares_message?` three times, which is keyed at an unknown tail as well as a proper one.
    // A program run by `fz2` defines the struct for the banner.
    assert_eq!((work.runs, work.shift_wakes), (15, 0));
}

/// A compiler fed the program's arguments, with its output discarded, and the
/// root `main` a user's code would run.
fn compiler_for_edits() -> (Compiler2<ConfiguredTelemetry>, RootId) {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.set_program_args(fz_runtime::exec_ctx::Argv::new(vec![b"ab".to_vec(), b"cd".to_vec()]));
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    (compiler, root)
}

/// What a settled program holds for each watched function: the stored inputs
/// answer and the runtime demand fact of every executable, in a stable order.
/// An empty `watched` watches every function.
fn runtime_demand_answers(compiler: &Compiler2<ConfiguredTelemetry>, root: RootId, watched: &[&str]) -> Vec<String> {
    let program = compiler.retained_backend_program(root);
    let world = compiler.world();
    let mut answers: Vec<String> = program
        .executables()
        .iter()
        .filter_map(|executable| {
            let name = world.function_ref(executable.key.activation.function).display_name();
            (watched.is_empty() || watched.contains(&name.as_ref())).then(|| {
                let demand = world
                    .runtime_demand(&executable.key)
                    .expect("the executable has a settled demand");
                assert_eq!(
                    world.runtime_demand_inputs(&executable.key),
                    Some(demand.input_demands.as_slice()),
                    "{name}'s two facts must publish the same inputs",
                );
                super::canon::canon_runtime_demand_fact(world, &executable.key, demand)
            })
        })
        .collect();
    answers.sort();
    answers
}

/// Check each edit against a fresh compiler, including both published facts for
/// every watched executable. Unchanged text and cold builds should never restart a group.
fn assert_edits_end_on_fresh(watched: &[&str], programs: &[impl AsRef<str>], expected: &[i64]) {
    assert_eq!(programs.len(), expected.len());
    let (mut kept, kept_root) = compiler_for_edits();
    let restarts = crate::telemetry::Capture::new();
    restarts.install(kept.telemetry(), &["fz", "compiler2", "runtime_demand", "restart"]);
    let mut previous = None;
    for (step, (source, &value)) in programs.iter().map(AsRef::as_ref).zip(expected).enumerate() {
        let before = restarts.events().len();
        let submission = || CodeSubmission {
            name: Some("program.fz".into()),
            text: source.into(),
        };
        let (mut fresh, fresh_root) = compiler_for_edits();
        fresh.submit_code(submission());
        kept.submit_code(submission());
        assert_eq!(
            fresh.run_root_interp(fresh_root),
            Ok(value),
            "fresh build at step {step}"
        );
        assert_eq!(
            kept.run_root_interp(kept_root),
            Ok(value),
            "retained build at step {step}"
        );
        assert_eq!(
            runtime_demand_answers(&kept, kept_root, watched),
            runtime_demand_answers(&fresh, fresh_root, watched),
            "settled demand after edit step {step}",
        );
        if previous.is_none() || previous == Some(source) {
            assert_eq!(
                restarts.events().len(),
                before,
                "only changed source can restart a demand group"
            );
        }
        previous = Some(source);
    }
    if programs.windows(2).any(|pair| pair[0].as_ref() != pair[1].as_ref()) {
        assert!(
            !restarts.events().is_empty(),
            "the edited group must discard stale answers"
        );
    }
}

/// `main` runs `a` on a three-field tuple and reports which body of `b` ran
/// first: `b` sends the tuple whole (3) or only its first field (7).
const WHICH_B_RAN: &str = "def main() do\n  [p, q] = System.argv()\n  n = length([p, q])\n  {x, _, _} = a({p, q, p}, n)\n  send(self(), x)\n  receive do\n    {_, _, _} -> 3\n    _ -> 7\n  end\nend\n";
const A_CALLS_B: &str = "def a(t, 0), do: t\ndef a(t, n), do: b(t, n - 1)\n";
const B_SENDS_WHOLE_AND_CALLS_A: &str = "def b(t, n) do\n  send(self(), t)\n  a(t, n)\nend\n";
const B_SENDS_FIELD_AND_CALLS_A: &str = "def b(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  a(t, n)\nend\n";
const B_SENDS_WHOLE_AND_STOPS: &str = "def b(t, _n) do\n  send(self(), t)\n  t\nend\n";
const B_SENDS_FIELD_AND_STOPS: &str = "def b(t, _n) do\n  {x, _, _} = t\n  send(self(), x)\n  t\nend\n";
const B_CALLS_C_AND_A: &str = "def b(t, n) do\n  c(t)\n  a(t, n)\nend\n";
const C_SENDS_WHOLE: &str = "def c(t) do\n  send(self(), t)\n  1\nend\n";
const C_SENDS_FIELD: &str = "def c(t) do\n  {x, _, _} = t\n  send(self(), x)\n  1\nend\n";

/// The same edit in free functions and in a named module exercises both source scopes.
fn check_cycle_edits(bodies: &[String], expected: &[i64]) {
    let free = bodies
        .iter()
        .map(|body| format!("{WHICH_B_RAN}{body}"))
        .collect::<Vec<_>>();
    assert_edits_end_on_fresh(&[], &free, expected);
    let caller = WHICH_B_RAN.replace("= a(", "= M.a(");
    let modules = bodies
        .iter()
        .map(|body| format!("{caller}defmodule M do\n{body}end\n"))
        .collect::<Vec<_>>();
    assert_edits_end_on_fresh(&[], &modules, expected);
}

#[test]
fn a_cycle_member_can_ask_for_less_after_an_edit() {
    let programs = [
        B_SENDS_WHOLE_AND_CALLS_A,
        B_SENDS_FIELD_AND_CALLS_A,
        B_SENDS_WHOLE_AND_CALLS_A,
        B_SENDS_FIELD_AND_CALLS_A,
    ]
    .map(|b| format!("{A_CALLS_B}{b}"));
    check_cycle_edits(&programs, &[3, 7, 3, 7]);
}

#[test]
fn editing_an_outside_callee_can_lower_the_cycles_demand() {
    let programs = [C_SENDS_WHOLE, C_SENDS_FIELD, C_SENDS_WHOLE, C_SENDS_FIELD]
        .map(|c| format!("{A_CALLS_B}{B_CALLS_C_AND_A}{c}"));
    check_cycle_edits(&programs, &[3, 7, 3, 7]);
}

#[test]
fn breaking_and_reclosing_a_cycle_rederives_its_inputs() {
    let programs = [
        B_SENDS_WHOLE_AND_CALLS_A,
        B_SENDS_FIELD_AND_STOPS,
        B_SENDS_WHOLE_AND_CALLS_A,
        B_SENDS_WHOLE_AND_STOPS,
        B_SENDS_FIELD_AND_CALLS_A,
    ]
    .map(|b| format!("{A_CALLS_B}{b}"));
    check_cycle_edits(&programs, &[3, 7, 3, 3, 7]);
}

#[test]
fn the_same_text_submitted_again_ends_on_a_fresh_compilers_answer() {
    // The fixture's `main` answers a tuple, whose handle differs between
    // compilers. This `main` answers a number that says whether the decoders
    // agree, and leaves the fixture's functions as they are.
    let fixture = include_str!("../../fixtures/01291_nested_recursive_decoders_conclude_together.fz");
    let source = fixture.replace("def main()", "def main_tuple()")
        + "def main() do\n  case main_tuple() do\n    {true, _, _} -> 1\n    _ -> 0\n  end\nend\n";
    assert_edits_end_on_fresh(&[], &[&source, &source, &source], &[1, 1, 1]);
}

const B_THEN_C_AND_A: &str = "def b(t, n) do\n  c(t, n)\n  a(t, n)\nend\n";
const C_STOPS_SENDING_WHOLE: &str = "def c(t, _n) do\n  send(self(), t)\n  1\nend\n";
const C_READS_FIELD_THEN_A: &str = "def c(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  a(t, n)\nend\n";
const C_WHOLE_THEN_A: &str = "def c(t, n) do\n  send(self(), t)\n  a(t, n)\nend\n";
/// `main` runs `a` on a three-field tuple and reports which body sent first.
const MAIN_A: &str = "def main() do\n  [p, q] = System.argv()\n  n = length([p, q])\n  {_, _, _} = a({p, q, p}, n)\n  receive do\n    {_, _, _} -> 3\n    _ -> 7\n  end\nend\n";

#[test]
fn an_edit_that_brings_an_outside_function_into_a_cycle_ends_on_a_fresh_compilers_answer() {
    let program = |c: &str| format!("{MAIN_A}{A_CALLS_B}{B_THEN_C_AND_A}{c}");
    let programs = [
        program(C_STOPS_SENDING_WHOLE),
        program(C_READS_FIELD_THEN_A),
        program(C_STOPS_SENDING_WHOLE),
        program(C_WHOLE_THEN_A),
    ];
    assert_edits_end_on_fresh(&["a", "b", "c"], &programs, &[3, 7, 3, 3]);
}

/// `main` runs `e` and then `a` on a three-field tuple, and reports which
/// body sent first.
const MAIN_E_THEN_A: &str = "def main() do\n  [p, q] = System.argv()\n  n = length([p, q])\n  e({p, q, p}, n)\n  {_, _, _} = a({p, q, p}, n)\n  receive do\n    {_, _, _} -> 3\n    _ -> 7\n  end\nend\n";
const B_THEN_E_AND_A: &str = "def b(t, n) do\n  send(self(), t)\n  e(t, n)\n  a(t, n)\nend\n";
const E_WHOLE_THEN_F: &str = "def e(t, n) do\n  send(self(), t)\n  f(t, n)\nend\n";
const E_FIELD_THEN_F: &str = "def e(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  f(t, n)\nend\n";
const F_STOPS_SENDING_WHOLE: &str = "def f(t, _n) do\n  send(self(), t)\n  t\nend\n";
const F_FIELD_THEN_A: &str = "def f(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  a(t, n)\nend\n";
const F_WHOLE_THEN_A: &str = "def f(t, n) do\n  send(self(), t)\n  a(t, n)\nend\n";

#[test]
fn an_edit_that_joins_a_cycle_through_a_later_callee_ends_on_a_fresh_compilers_answer() {
    let apart = format!("{MAIN_E_THEN_A}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_A}{E_WHOLE_THEN_F}{F_STOPS_SENDING_WHOLE}");
    let program = |e: &str, f: &str| format!("{MAIN_E_THEN_A}{A_CALLS_B}{B_THEN_E_AND_A}{e}{f}");
    let programs = [
        apart.clone(),
        program(E_WHOLE_THEN_F, F_FIELD_THEN_A),
        apart,
        program(E_FIELD_THEN_F, F_WHOLE_THEN_A),
    ];
    assert_edits_end_on_fresh(&["a", "b", "e", "f"], &programs, &[3, 3, 3, 7]);
}

#[test]
fn two_specializations_count_three_leaves_without_a_demand_storm() {
    let work = runtime_demand_work(
        "def main(), do: leaves(tree(1))

def leaves({:node, left, right}), do: leaves(left) + leaves(right)
def leaves(_leaf), do: 1

def tree(0), do: :leaf
def tree(_), do: {:node, :leaf, {:node, tree(0), tree(0)}}",
        3,
    );
    assert!(
        work.runs <= 41,
        "counting three leaves ran {} runtime-demand jobs",
        work.runs
    );
}

/// `a` calls `b`, `b` calls `c`, and `c` calls `a`. In that cycle `c` holds a
/// key seated in the cycle entered at `a`. When an edit makes `c` stop, `b`
/// calls `c` under a key of its own and nothing claims the seated one: it has
/// no input rows to compute from, so its runtime-demand job retires, and the
/// seed job is never given such a key.
#[test]
fn a_cycle_key_nothing_claims_retires_its_runtime_demand_and_is_never_seeded() {
    let (mut compiler, root) = compiler_for_edits();
    let retired_cycle_demands = Rc::new(RefCell::new(0));
    let seated_seeds = Rc::new(RefCell::new(0));
    let counted = Rc::clone(&retired_cycle_demands);
    compiler.telemetry().attach_raw_event2::<World, JobRetirement, _>(
        &["fz", "compiler2", "job", "retired"],
        move |_, _, _, _, retirement| {
            if let Job::DeriveRuntimeDemand(executable) = &retirement.job
                && executable.activation.seat.is_some()
                && matches!(retirement.ground, RetirementGround::UnclaimedActivation)
            {
                *counted.borrow_mut() += 1;
            }
        },
    );
    let counted = Rc::clone(&seated_seeds);
    compiler.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if matches!(&completion.job, Job::SeedActivation(key) if key.seat.is_some()) {
                *counted.borrow_mut() += 1;
            }
        },
    );
    let program = |c: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_C}{c}");
    let sources = [program(C_CALLS_A), program(C_STOPS), program(C_CALLS_A)];
    let results: Vec<_> = sources
        .into_iter()
        .map(|text| {
            compiler.submit_code(CodeSubmission {
                name: Some("program.fz".into()),
                text,
            });
            compiler.run_root_interp(root)
        })
        .collect();
    assert_eq!(results, [Ok(3), Ok(3), Ok(3)]);
    assert!(
        *retired_cycle_demands.borrow() >= 1,
        "the runtime demand of a cycle key nothing claims retires"
    );
    assert_eq!(*seated_seeds.borrow(), 0, "no seed job runs for a key a cycle supplies");
}

/// A materialized body belongs to an executable something reaches. When an
/// edit stops the cycle's call into `c`, nothing claims the key `c` held
/// seated in the cycle, so the materialization of that key retires with its
/// siblings and the body it published goes with it.
#[test]
fn a_cycle_key_nothing_claims_retires_its_materialized_body() {
    let (mut compiler, root) = compiler_for_edits();
    let retired = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&retired);
    compiler.telemetry().attach_raw_event2::<World, JobRetirement, _>(
        &["fz", "compiler2", "job", "retired"],
        move |_, _, _, _, retirement| {
            if let Job::DeriveMaterializedExecutable(executable) = &retirement.job
                && matches!(retirement.ground, RetirementGround::UnclaimedActivation)
            {
                sink.borrow_mut().push(executable.clone());
            }
        },
    );
    let program = |c: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_C}{c}");
    for text in [program(C_CALLS_A), program(C_STOPS)] {
        compiler.submit_code(CodeSubmission {
            name: Some("program.fz".into()),
            text,
        });
        assert_eq!(compiler.run_root_interp(root), Ok(3));
    }
    let retired = retired.borrow();
    assert!(
        retired.iter().any(|executable| executable.activation.seat.is_some()),
        "the seated key's materialization retires once nothing claims it: {retired:?}"
    );
    for executable in retired.iter() {
        assert!(
            compiler.world().materialized(executable).is_none(),
            "a retired materialization releases its body: {executable:?}"
        );
    }
}

#[test]
fn an_edit_that_breaks_a_three_function_cycle_twice_ends_on_a_fresh_compilers_answer() {
    let program = |c: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_C}{c}");
    let programs = [
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
    ];
    assert_edits_end_on_fresh(&["a", "b", "c"], &programs, &[3, 3, 3, 3, 3]);
}

/// A runtime demand whose activation nothing claims any more is known to ask
/// nothing of its inputs, and its job retires with that answer. A demand an
/// edit has not yet re-derived can still be waiting on it, and it hears an
/// answer instead of waiting for one that never comes. The answer is known only
/// once a claim has been withdrawn: in a fresh compile every claimer runs
/// before the demand it claims, and no demand retires.
#[test]
fn a_demand_nothing_claims_any_more_answers_that_it_asks_nothing() {
    let program = |c: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_C}{c}");
    let sources = [
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
    ];
    let observe = |compiler: &mut Compiler2<ConfiguredTelemetry>| {
        let analysed: Rc<RefCell<Vec<super::ActivationKey>>> = Rc::default();
        let retired: Rc<RefCell<Vec<(super::ExecutableKey, bool)>>> = Rc::default();
        let seen = Rc::clone(&analysed);
        compiler.telemetry().attach_raw_event2::<World, JobCompletion, _>(
            &["fz", "compiler2", "work_graph", "applied"],
            move |_, _, _, _, completion| {
                if let Job::AnalyzeActivation(key) = &completion.job
                    && !completion.retired
                {
                    seen.borrow_mut().push(key.clone());
                }
            },
        );
        let (claimed_before, kept) = (Rc::clone(&analysed), Rc::clone(&retired));
        compiler.telemetry().attach_raw_event2::<World, JobRetirement, _>(
            &["fz", "compiler2", "job", "retired"],
            move |_, _, _, _, retirement| {
                if let Job::DeriveRuntimeDemand(executable) = &retirement.job
                    && matches!(retirement.ground, RetirementGround::UnclaimedActivation)
                {
                    let known = claimed_before.borrow().contains(&executable.activation);
                    kept.borrow_mut().push((executable.clone(), known));
                }
            },
        );
        retired
    };
    let (mut kept, kept_root) = compiler_for_edits();
    let kept_retired = observe(&mut kept);
    let mut unclaimed_answers_checked = 0;
    for (step, text) in sources.iter().enumerate() {
        kept.submit_code(CodeSubmission {
            name: Some("program.fz".into()),
            text: text.clone(),
        });
        assert_eq!(kept.run_root_interp(kept_root), Ok(3), "retained build at step {step}");
        let transported = kept.retained_backend_program(kept_root);
        let world = kept.world();
        for (executable, known) in kept_retired.borrow_mut().drain(..) {
            assert!(
                known,
                "step {step}: {executable:?} retired before anything had claimed it"
            );
            if world.has_fact(&FactKey::Activation(executable.activation.clone())) {
                continue;
            }
            assert!(
                transported.executables().iter().all(|built| built.key != executable),
                "step {step}: {executable:?} is claimed by nothing, so nothing is built for it"
            );
            unclaimed_answers_checked += 1;
            let nothing = vec![super::RuntimeDemand::ignore(); executable.input_len(world.types())];
            assert_eq!(
                world.runtime_demand_inputs(&executable),
                Some(nothing.as_slice()),
                "step {step}: {executable:?} is claimed by nothing, so it asks nothing of its inputs"
            );
        }
        let (mut fresh, fresh_root) = compiler_for_edits();
        let fresh_retired = observe(&mut fresh);
        fresh.submit_code(CodeSubmission {
            name: Some("program.fz".into()),
            text: text.clone(),
        });
        assert_eq!(fresh.run_root_interp(fresh_root), Ok(3), "fresh build at step {step}");
        assert!(
            fresh_retired.borrow().is_empty(),
            "step {step}: a fresh compile retires no demand, since every claimer runs before the demand it claims"
        );
    }
    assert!(
        unclaimed_answers_checked > 0,
        "breaking the cycle leaves a demand that nothing claims"
    );
}

/// `main` runs `a` then `c` on a three-field tuple and reports which body
/// sent first: the whole tuple (3) or a field of it (7).
const MAIN_A_THEN_C: &str = "def main() do\n  [p, q] = System.argv()\n  n = length([p, q])\n  {_, _, _} = a({p, q, p}, n)\n  {_, _, _} = c({p, q, p}, n)\n  receive do\n    {_, _, _} -> 3\n    _ -> 7\n  end\nend\n";
const J_A_BASE_AND_B: &str = "def a(t, 0), do: t\ndef a(t, n), do: b(t, n - 1)\n";
const C_BASE_AND_D: &str = "def c(t, 0), do: t\ndef c(t, n), do: d(t, n - 1)\n";
const J_B_WHOLE_THEN_A: &str = "def b(t, n) do\n  send(self(), t)\n  a(t, n)\nend\n";
const B_FIELD_THEN_C_AND_A: &str = "def b(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  c(t, n)\n  a(t, n)\nend\n";
const B_WHOLE_THEN_C_AND_A: &str = "def b(t, n) do\n  send(self(), t)\n  c(t, n)\n  a(t, n)\nend\n";
const D_WHOLE_THEN_C: &str = "def d(t, n) do\n  send(self(), t)\n  c(t, n)\nend\n";
const D_FIELD_THEN_A_AND_C: &str = "def d(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  a(t, n)\n  c(t, n)\nend\n";
const D_WHOLE_THEN_A_AND_C: &str = "def d(t, n) do\n  send(self(), t)\n  a(t, n)\n  c(t, n)\nend\n";

#[test]
fn an_edit_that_joins_two_cycles_ends_on_a_fresh_compilers_answer() {
    let program = |b: &str, d: &str| format!("{MAIN_A_THEN_C}{J_A_BASE_AND_B}{b}{C_BASE_AND_D}{d}");
    let apart = program(J_B_WHOLE_THEN_A, D_WHOLE_THEN_C);
    let programs = [
        apart.clone(),
        program(B_WHOLE_THEN_C_AND_A, D_FIELD_THEN_A_AND_C),
        apart,
        program(B_FIELD_THEN_C_AND_A, D_WHOLE_THEN_A_AND_C),
    ];
    assert_edits_end_on_fresh(&["a", "b", "c", "d"], &programs, &[3, 3, 3, 7]);
}

const B_SENDS_WHOLE_AND_CALLS_C: &str = "def b(t, n) do\n  send(self(), t)\n  c(t, n)\nend\n";
const C_CALLS_A: &str = "def c(t, n), do: a(t, n)\n";
const C_STOPS: &str = "def c(t, _n), do: t\n";

/// A seated key is its caller's discovery: the cycle's entry supplies its
/// slots as input evidence, and a member's call claims it. When an edit stops
/// the call, the claim goes, and the evidence must go with it. Evidence that
/// outlives its claim makes the key look as if it named its own inputs, so
/// its executables stand for a caller that no longer exists.
#[test]
fn a_seated_key_keeps_input_evidence_only_while_something_claims_it() {
    let program = |c: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_C}{c}");
    let sources = [
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
    ];
    let (mut kept, kept_root) = compiler_for_edits();
    let seated: Rc<RefCell<Vec<super::ActivationKey>>> = Rc::default();
    let seen = Rc::clone(&seated);
    kept.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            let mut seen = seen.borrow_mut();
            for key in &completion.activation_input_changed {
                if key.seat.is_some() && !seen.contains(key) {
                    seen.push(key.clone());
                }
            }
        },
    );
    let mut evidence_checked = 0;
    for (step, text) in sources.iter().enumerate() {
        kept.submit_code(CodeSubmission {
            name: Some("program.fz".into()),
            text: text.clone(),
        });
        assert_eq!(kept.run_root_interp(kept_root), Ok(3), "retained build at step {step}");
        let world = kept.world();
        for key in seated.borrow().iter() {
            if !world.has_fact(&FactKey::ActivationInputs(key.clone())) {
                continue;
            }
            evidence_checked += 1;
            assert!(
                world.has_fact(&FactKey::Activation(key.clone())),
                "step {step}: {key:?} keeps input evidence that nothing claims"
            );
        }
    }
    assert!(evidence_checked > 0, "the cycle seats a key with input evidence");
}

/// Breaking a cycle leaves keys its members seated, which nothing claims any
/// more and whose inputs only a caller supplied. Nothing is built for such a
/// key, so no job about one of its executables runs its body: each retires,
/// and its readers hear that what it answers does not exist, so the jobs the
/// old cycle left waiting on one another retire in turn.
#[test]
fn no_job_about_an_executable_nothing_claims_runs_its_body() {
    let program = |c: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{B_SENDS_WHOLE_AND_CALLS_C}{c}");
    let sources = [
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
        program(C_STOPS),
        program(C_CALLS_A),
    ];
    let (mut kept, kept_root) = compiler_for_edits();
    let ran_unclaimed: Rc<RefCell<Vec<Job>>> = Rc::default();
    let retired_executable_jobs = Rc::new(RefCell::new(0));
    let (ran, retired) = (Rc::clone(&ran_unclaimed), Rc::clone(&retired_executable_jobs));
    kept.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, world, completion| {
            if matches!(completion.job, Job::AnalyzeActivation(_)) || completion.job.subject_activation().is_none() {
                return;
            }
            if completion.retired {
                *retired.borrow_mut() += 1;
            } else if completion.job.lacks_its_claim(world).is_some() {
                ran.borrow_mut().push(completion.job.clone());
            }
        },
    );
    for (step, text) in sources.iter().enumerate() {
        kept.submit_code(CodeSubmission {
            name: Some("program.fz".into()),
            text: text.clone(),
        });
        assert_eq!(kept.run_root_interp(kept_root), Ok(3), "retained build at step {step}");
        assert_eq!(
            ran_unclaimed.borrow().as_slice(),
            &[] as &[Job],
            "step {step}: a job about an executable nothing claims ran its body"
        );
    }
    assert!(
        *retired_executable_jobs.borrow() > 0,
        "breaking the cycle retires jobs about the executables it seated"
    );
}
