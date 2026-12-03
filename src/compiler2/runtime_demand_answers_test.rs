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
use super::{
    CodeSubmission, Compiler2, ExecutableNeed, FactKey, Job, JobRetirement, RetirementGround, RootSubmission,
    RunFailure,
};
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

// A kept compiler that is given an edited source ends on the answers a fresh compiler gives the
// same source.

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
                format!(
                    "{name}: inputs {:?}, fact {:?}",
                    world.runtime_demand_inputs(&executable.key),
                    world
                        .runtime_demand(&executable.key)
                        .map(|demand| &demand.input_demands)
                )
            })
        })
        .collect();
    answers.sort();
    answers
}

/// Submits each source in turn to one kept compiler, and to a fresh compiler
/// given only that source. After every submission the two must agree on the
/// program's result and, when it ran, on the runtime-demand answers of the
/// watched functions. Returns the kept compiler's results.
fn assert_kept_ends_on_fresh(watched: &[&str], sources: &[&str]) -> Vec<Result<i64, RunFailure>> {
    let (mut kept, kept_root) = compiler_for_edits();
    let mut results = Vec::new();
    for (step, source) in sources.iter().enumerate() {
        let submission = || CodeSubmission {
            name: Some("program.fz".into()),
            text: (*source).into(),
        };
        let (mut fresh, fresh_root) = compiler_for_edits();
        fresh.submit_code(submission());
        kept.submit_code(submission());
        let fresh_result = fresh.run_root_interp(fresh_root);
        let kept_result = kept.run_root_interp(kept_root);
        assert_eq!(
            kept_result, fresh_result,
            "step {step}: the kept result is the fresh result"
        );
        if fresh_result.is_ok() {
            assert_eq!(
                runtime_demand_answers(&kept, kept_root, watched),
                runtime_demand_answers(&fresh, fresh_root, watched),
                "step {step}: the kept runtime demand answers are the fresh ones"
            );
        }
        results.push(kept_result);
    }
    results
}

/// `main` runs `a` on a three-field tuple and reports which body of `b` ran
/// first: `b` sends the tuple whole (3) or only its first field (7).
const WHICH_B_RAN: &str = "def main() do\n  [p, q] = System.argv()\n  n = length([p, q])\n  {x, _, _} = a({p, q, p}, n)\n  send(self(), x)\n  receive do\n    {_, _, _} -> 3\n    _ -> 7\n  end\nend\n";
const A_CALLS_B: &str = "def a(t, 0), do: t\ndef a(t, n), do: b(t, n - 1)\n";
const B_SENDS_WHOLE_AND_CALLS_A: &str = "def b(t, n) do\n  send(self(), t)\n  a(t, n)\nend\n";
const B_SENDS_FIELD_AND_CALLS_A: &str = "def b(t, n) do\n  {x, _, _} = t\n  send(self(), x)\n  a(t, n)\nend\n";
const B_SENDS_WHOLE_AND_STOPS: &str = "def b(t, _n) do\n  send(self(), t)\n  t\nend\n";
const B_SENDS_FIELD_AND_STOPS: &str = "def b(t, _n) do\n  {x, _, _} = t\n  send(self(), x)\n  t\nend\n";

/// Runs the programs as one edit sequence, and expects each step's result.
fn assert_edits_end_on_fresh(watched: &[&str], programs: &[String], expected: &[i64]) {
    let sources: Vec<&str> = programs.iter().map(String::as_str).collect();
    let results = assert_kept_ends_on_fresh(watched, &sources);
    let expected: Vec<Result<i64, RunFailure>> = expected.iter().copied().map(Ok).collect();
    assert_eq!(results, expected, "each step's results");
}

const A_BASE_AND_B: &str = "def a(t, 0), do: t\ndef a(t, n), do: b(t, n - 1)\n";
const B_WHOLE_THEN_A: &str = "def b(t, n) do\n  send(self(), t)\n  a(t, n)\nend\n";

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
    let apart = format!("{MAIN_E_THEN_A}{A_BASE_AND_B}{B_WHOLE_THEN_A}{E_WHOLE_THEN_F}{F_STOPS_SENDING_WHOLE}");
    let program = |e: &str, f: &str| format!("{MAIN_E_THEN_A}{A_BASE_AND_B}{B_THEN_E_AND_A}{e}{f}");
    let programs = [
        apart.clone(),
        program(E_WHOLE_THEN_F, F_FIELD_THEN_A),
        apart,
        program(E_FIELD_THEN_F, F_WHOLE_THEN_A),
    ];
    assert_edits_end_on_fresh(&["a", "b", "e", "f"], &programs, &[3, 3, 3, 7]);
}

/// The cycle `a`, `b` is broken and closed again while the kept compiler
/// still holds `b` as it was outside the cycle. `b`'s call mints a key for
/// `a` that sits in a cycle entered at `b`, and then `a` withdraws that `b`:
/// nothing claims the minted key, and its runtime demand has no input rows to
/// compute from. That job retires, and the seed job, which can state no row
/// for a key a cycle supplies, is never given such a key.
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
    let program = |b: &str| format!("{WHICH_B_RAN}{A_CALLS_B}{b}");
    let sources = [
        program(B_SENDS_WHOLE_AND_CALLS_A),
        program(B_SENDS_FIELD_AND_STOPS),
        program(B_SENDS_WHOLE_AND_CALLS_A),
        program(B_SENDS_WHOLE_AND_STOPS),
        program(B_SENDS_FIELD_AND_CALLS_A),
    ];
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
    assert_eq!(results, [Ok(3), Ok(7), Ok(3), Ok(3), Ok(7)]);
    assert!(
        *retired_cycle_demands.borrow() >= 1,
        "the runtime demand of a cycle key nothing claims retires"
    );
    assert_eq!(*seated_seeds.borrow(), 0, "no seed job runs for a key a cycle supplies");
}
