//! When a missing return is a proof that there is none.

use super::*;
use crate::compiler2::drive::{ExecutionContext, ProductAddress};
use crate::compiler2::drive_harness::metadata_str;
use crate::compiler2::identity::{ExecutableNeed, RootId};
use crate::compiler2::product_drive::drive_retained_product;
use crate::compiler2::pull::{ProductKey, ProductScope, ProductSessions};
use crate::compiler2::semantic::ReturnEvidence;
use crate::compiler2::{ExecutableKey, Job, ModuleId, jobs};
use crate::telemetry::{Capture, ConfiguredTelemetry};
use fz_engine::DriveOutcome;
use std::cell::RefCell;
use std::rc::Rc;

type Heard<T> = Rc<RefCell<Vec<T>>>;

/// A program whose analysis has settled.
struct Settled {
    tel: ConfiguredTelemetry,
    world: World,
    root: RootId,
    /// The activations whose return moved, once for each time it did.
    answered: Heard<ActivationKey>,
}

impl Settled {
    fn of(source: &str) -> Self {
        let tel = ConfiguredTelemetry::new();
        let answered = Heard::default();
        let heard = Rc::clone(&answered);
        tel.attach_raw_event2::<World, ActivationKey, _>(
            &["fz", "compiler2", "return_type", "defined"],
            move |_, _, _, _, key| heard.borrow_mut().push(key.clone()),
        );
        let mut world = World::new();
        world.submit_code(Some("return_proof.fz".to_string()), source.to_string());
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        assert!(matches!(
            ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ));
        Self {
            tel,
            world,
            root,
            answered,
        }
    }

    /// The one activation of `name` that answered, whatever it was called with.
    fn answering(&mut self, name: &str, arity: usize) -> ActivationKey {
        let function = self.world.reference_function(ModuleId::GLOBAL, name, arity);
        let answered = self.answered.borrow();
        let mut answers = answered.iter().filter(|key| key.function == function);
        let first = answers.next().unwrap_or_else(|| panic!("{name}/{arity} answers"));
        assert!(answers.all(|key| key == first), "one activation of {name}/{arity}");
        first.clone()
    }

    /// The one activation of `name` the program analysed.
    fn activation(&mut self, name: &str, arity: usize) -> ActivationKey {
        let function = self.world.reference_function(ModuleId::GLOBAL, name, arity);
        let main = self.world.root_function(self.root);
        if function == main {
            return self.world.activation_key(self.root, main, &[]);
        }
        let int = self.world.types_mut().int();
        self.world.activation_key(self.root, function, &vec![int; arity])
    }

    /// Builds the program, which settles every fact its code is made from.
    /// Whether it could.
    fn build(&mut self) -> bool {
        self.build_into(&mut ProductSessions::default())
    }

    fn build_into(&mut self, sessions: &mut ProductSessions) -> bool {
        let program = ProductAddress::of(ProductKey::RootBackendProduct(self.root), self.root);
        drive_retained_product(&mut self.world, &self.tel, sessions, program).is_ok()
    }

    /// Builds the program and names the executables its code was made of.
    fn build_executables(&mut self) -> HashSet<ExecutableKey> {
        let mut sessions = ProductSessions::default();
        assert!(self.build_into(&mut sessions), "the program compiles");
        let session = sessions
            .get(ProductScope::Root(self.root))
            .expect("the root built its products");
        session
            .memo()
            .abi_executables()
            .map(|(executable, _)| executable.clone())
            .collect()
    }

    fn run(&mut self, job: &Job) -> Result<crate::compiler2::drive::JobEffects, fz_engine::FatalError> {
        jobs::run(&mut ExecutionContext::new(&mut self.world, &self.tel), job)
    }

    /// Analyses `key` again as the drive would. With `answer` the analysis
    /// ends with that return instead of the one it found. The readers it wakes.
    fn analyse_again(&mut self, key: &ActivationKey, answer: Option<PathResult>) -> Vec<Job> {
        let job = Job::AnalyzeActivation(key.clone());
        let mut effects = self.run(&job).expect("the activation is analysed again");
        if let Some(answer) = answer {
            let published = ExecutionContext::new(&mut self.world, &self.tel)
                .publish_activation_return(key, ReturnEvidence::Whole(answer), std::collections::BTreeMap::new());
            let moved = published.into_iter().filter_map(|(fact, moved)| moved.then_some(fact));
            effects.changed.extend(moved);
        }
        let completion = self.world.complete_job(job, effects);
        completion.wakes.iter().map(|wake| wake.job.clone()).collect()
    }

    fn derive_facts(
        &mut self,
        activation: ActivationKey,
    ) -> Result<crate::compiler2::drive::JobEffects, fz_engine::FatalError> {
        self.run(&Job::DeriveExecutableFacts(ExecutableKey {
            activation,
            need: ExecutableNeed::Value,
        }))
    }

    /// What the code made from now on concludes of the return of each executable.
    fn hear_conclusions(&self) -> Heard<(ExecutableKey, ConcludedReturn)> {
        let concluded = Heard::default();
        let heard = Rc::clone(&concluded);
        self.tel.attach_raw_event2::<ExecutableKey, ConcludedReturn, _>(
            &["fz", "compiler2", "return_type", "concluded"],
            move |_, _, _, executable, answer| heard.borrow_mut().push((executable.clone(), *answer)),
        );
        concluded
    }

    /// The activations proven, from now on, to have no open path that answers
    /// more, one entry for each proof.
    fn hear_proofs(&self) -> Heard<ActivationKey> {
        let proven = Heard::default();
        let heard = Rc::clone(&proven);
        self.tel.attach_raw_event1::<Vec<ActivationKey>, _>(
            &["fz", "compiler2", "return_type", "closed"],
            move |_, _, _, members| heard.borrow_mut().extend(members.iter().cloned()),
        );
        proven
    }

    /// The analysis of `key` publishes that it could not type its input.
    fn publish_unknown(&mut self, key: &ActivationKey) {
        self.analyse_again(key, Some(PathResult::Unknown(UnknownWhy::ClauseInputShort)));
    }
}

const NO_BASE_CASE: Result<ConcludedReturn, Unanswered> = Ok(ConcludedReturn::NoBaseCase);

/// Two functions that only hand off to each other.
const MUTUAL_LOOP: &str = "def spin(x), do: turn(x)\ndef turn(x), do: spin(x)\ndef main(), do: spin(0)\n";

/// Every function of the loop only passes on what another of them returns, so
/// each of them never returns, and neither does whoever calls into it. Building
/// the program draws that conclusion for each and says so.
#[test]
fn a_loop_whose_functions_wait_only_for_each_other_has_no_base_case() {
    let loops: [(&str, &[(&str, usize)]); 2] = [
        (
            "def spin(x), do: spin(x)\ndef main(), do: spin(0)\n",
            &[("spin", 1), ("main", 0)],
        ),
        (MUTUAL_LOOP, &[("spin", 1), ("turn", 1), ("main", 0)]),
    ];
    for (source, functions) in loops {
        let mut settled = Settled::of(source);
        let concluded = settled.hear_conclusions();
        assert!(settled.build(), "an endless loop compiles: {source}");
        for &(name, arity) in functions {
            let activation = settled.activation(name, arity);
            assert!(
                concluded
                    .borrow()
                    .iter()
                    .any(|(executable, answer)| executable.activation == activation
                        && *answer == ConcludedReturn::NoBaseCase),
                "{name}/{arity} of {source}"
            );
        }
    }
}

/// A proof that a loop has no way out is about every function in it, so it is
/// drawn once however many calls lead into the loop and however many
/// executables are made of it.
#[test]
fn a_loop_is_proven_once_however_many_calls_ask() {
    let mut settled = Settled::of(concat!(
        "def spin(x), do: turn(x)\n",
        "def turn(x), do: spin(x)\n",
        "def left(x), do: spin(x)\n",
        "def right(x), do: turn(x)\n",
        "def main() do\n",
        "  case length([1, 2]) do\n    0 -> left(1)\n    1 -> right(1)\n    _ -> {spin(1), turn(2)}\n  end\n",
        "end\n",
    ));
    let proven = settled.hear_proofs();

    assert!(settled.build(), "a program of endless loops compiles");

    for (name, arity) in [("spin", 1), ("turn", 1), ("left", 1), ("right", 1), ("main", 0)] {
        let activation = settled.activation(name, arity);
        let times = proven.borrow().iter().filter(|member| **member == activation).count();
        assert_eq!(times, 1, "{name}/{arity}");
    }
}

/// `choose/1` answers `:ok` for 0 and hands everything else to `spin/1`.
const VALUE_BESIDE_A_LOOP: &str = concat!(
    "def spin(x), do: spin(x)\n",
    "def choose(0), do: :ok\n",
    "def choose(x), do: spin(x)\n",
    "def outer(x), do: choose(x)\n",
    "def main(), do: outer(length([1, 2]))\n",
);

/// A stored value says that it is all the function returns. A function that
/// calls one whose return is open cannot say that, so it stores its value as
/// the value so far, and what it stores of a call cycle is never whole. The
/// conclusion is drawn from the stored returns by asking for it.
#[test]
fn a_function_that_calls_an_open_one_is_open_until_its_return_is_concluded() {
    let read = UnknownWhy::PartnerRead;
    let mut settled = Settled::of(concat!(
        "def spin(x), do: spin(x)\n",
        "def choose(0), do: :ok\n",
        "def choose(x), do: spin(x)\n",
        "def outer(x), do: choose(x)\n",
        "def add(0), do: 0\n",
        "def add(x), do: x + add(x - 1)\n",
        "def ping(0), do: :ok\n",
        "def ping(x), do: pong(x - 1)\n",
        "def pong(0), do: :ok\n",
        "def pong(x), do: ping(x - 1)\n",
        "def forever(x) do\n  add(x)\n  forever(x)\nend\n",
        "def plain(x), do: x\n",
        "def main() do\n",
        "  n = length([1, 2])\n",
        "  case n do\n    0 -> outer(n)\n    1 -> forever(n)\n    _ -> {add(n), ping(n), plain(n)}\n  end\n",
        "end\n",
    ));
    let (ok, int) = (
        settled.world.types_mut().atom_lit("ok"),
        settled.world.types_mut().int(),
    );
    let (so_far, unknown) = (|ty| PathResult::ValueSoFar(ty, read), PathResult::Unknown(read));
    let value = |ty| ConcludedReturn::Value(ty);
    for (name, stored, concluded) in [
        ("spin", unknown, ConcludedReturn::NoBaseCase),
        ("choose", so_far(ok), value(ok)),
        ("outer", so_far(ok), value(ok)),
        ("add", so_far(int), value(int)),
        ("ping", so_far(ok), value(ok)),
        ("pong", so_far(ok), value(ok)),
        ("forever", unknown, ConcludedReturn::NoBaseCase),
        ("plain", PathResult::Value(int), value(int)),
    ] {
        let activation = settled.activation(name, 1);
        assert_eq!(
            settled.world.activation_return(&activation),
            Some(stored),
            "{name}/1 stores"
        );
        assert_eq!(
            settled.world.conclude_return(&settled.tel, &activation),
            Ok(concluded),
            "{name}/1 concludes"
        );
    }
}

/// `go/2` is called first with a callback that always stops it, and then with
/// one that makes it call itself.
const LATE_CALLBACK: &str = concat!(
    "def run(f, n), do: go(f, n)\n",
    "def go(f, n) do\n",
    "  case f.(n) do\n    {:halt, a} -> a\n    {:cont, a} -> go(f, a)\n  end\n",
    "end\n",
    "def main() do\n",
    "  a = run(fn x -> {:halt, x} end, length([1]))\n",
    "  run(fn x -> if x > 3, do: {:halt, x}, else: {:cont, x + 1} end, a)\n",
    "end\n",
);

/// With the first callback alone `go/2` answers whole, and so does `run/2`,
/// which calls it. With the second, `go/2` reads its own standing answer, which
/// it is still deriving, so that answer cannot tell it that nothing more comes.
/// `run/2` took the answer about the first callback for the whole before `go/2`
/// had seen the second, and has to take that back.
#[test]
fn a_function_that_comes_to_call_itself_opens_its_own_return_and_its_callers() {
    let mut settled = Settled::of(LATE_CALLBACK);
    let int = settled.world.types_mut().int();
    for name in ["go", "run"] {
        let activation = settled.answering(name, 2);
        assert_eq!(
            settled.world.activation_return(&activation),
            Some(PathResult::ValueSoFar(int, UnknownWhy::PartnerRead)),
            "{name}/2 stores"
        );
        assert_eq!(
            settled.world.conclude_return(&settled.tel, &activation),
            Ok(ConcludedReturn::Value(int)),
            "{name}/2 concludes"
        );
    }
}

/// A caller that took its callee's value for all there is reads the callee again
/// when that stops being so, though the value stands. It has nothing to read
/// again when the callee's value turns out to be all after all: the caller is
/// open for its callee, and asking for its conclusion reads the callee as it is.
#[test]
fn a_return_that_opens_wakes_its_readers_and_one_that_closes_does_not() {
    let mut settled =
        Settled::of("def give(x), do: x\ndef outer(x), do: give(x)\ndef main(), do: outer(length([1]))\n");
    let (give, outer) = (settled.activation("give", 1), settled.activation("outer", 1));
    let int = settled.world.types_mut().int();
    let caller = Job::AnalyzeActivation(outer.clone());

    let opened = PathResult::ValueSoFar(int, UnknownWhy::ClauseInputShort);
    let woken = settled.analyse_again(&give, Some(opened));
    assert!(woken.contains(&caller), "the value may no longer be all: {woken:?}");
    settled.analyse_again(&outer, None);
    assert!(
        settled.world.conclude_return(&settled.tel, &outer).is_err(),
        "outer/1 stands on what give/1 never learned"
    );

    let woken = settled.analyse_again(&give, None);
    assert!(
        !woken.contains(&caller),
        "the value outer/1 read is unchanged: {woken:?}"
    );
    assert_eq!(
        settled.world.conclude_return(&settled.tel, &outer),
        Ok(ConcludedReturn::Value(int)),
        "outer/1 is whole as soon as give/1 is"
    );
}

/// While a program is being derived, a caller can take a value for all there is
/// and be wrong: `run/2` passes `go/2` a callback that makes it loop, and reads
/// what `go/2` had answered for the callback before. No code may be made of
/// that. Where the program is settled, a call that counts its callee's return as
/// whole has a callee whose return is whole.
#[test]
fn no_settled_call_takes_an_open_return_for_the_whole() {
    let mut settled = Settled::of(LATE_CALLBACK);
    let concluded = settled.hear_conclusions();
    assert!(settled.build(), "the program compiles");
    let compiled: HashSet<ActivationKey> = concluded
        .borrow()
        .iter()
        .map(|(executable, _)| executable.activation.clone())
        .collect();
    let go = settled.answering("go", 2);
    let world = &settled.world;
    let calls: Vec<_> = compiled
        .iter()
        .flat_map(|caller| {
            let analysis = world.activation_analysis(caller).expect("compiled code was analysed");
            analysis.callsites.iter().filter_map(|&callsite| {
                world.callsite_summary(&CallSiteKey {
                    activation: caller.clone(),
                    callsite,
                })
            })
        })
        .flat_map(|summary| &summary.targets)
        .collect();
    assert!(
        calls.iter().any(|target| target.activation.as_ref() == Some(&go)),
        "the calls of go/2 are among those looked at"
    );
    let settled_calls: Vec<(PathResult, ActivationKey)> = calls
        .iter()
        .filter_map(|target| Some((target.return_ty, target.activation.clone()?)))
        .collect();
    let world = &mut settled.world;
    for (return_ty, callee) in settled_calls {
        let open = |answer: PathResult| answer.open().is_some();
        assert!(
            open(return_ty) || !world.activation_return(&callee).is_some_and(open),
            "a settled call counts the open return of {} as whole",
            world.function_ref(callee.function).display_name()
        );
    }
}

/// `get/1` calls what an earlier round of itself returned. At first that is only
/// the function that calls `down/1`, and the call names it. Then a message
/// widens it to any value at all, and the call names nothing: it answers any
/// value, and that is whole. The call site still keeps `down/1` from the earlier
/// round, with a return nobody asked for again. No code may read that return, so
/// a call that named nothing in its last round is not among those that code is
/// made of. In every call that is, a whole answer means that each target's is.
#[test]
fn a_target_kept_from_an_earlier_round_never_reaches_settled_code() {
    let mut settled = Settled::of(concat!(
        "def down(0), do: 1\n",
        "def down(n), do: down(n - 1)\n",
        "def get(0), do: fn x -> down(x) end\n",
        "def get(n) do\n",
        "  f = get(n - 1)\n",
        "  f.(2)\n",
        "  receive do\n    message -> message\n  end\n",
        "end\n",
        "def main(), do: get(length([1]))\n",
    ));
    let executables = settled.build_executables();
    let world = &settled.world;
    let open = |answer: PathResult| answer.open().is_some();
    let open_behind_a_whole_answer: HashSet<_> = world
        .callsites
        .resolved_sites()
        .filter(|(_, summary)| !open(summary.return_ty) && summary.targets.iter().any(|target| open(target.return_ty)))
        .map(|(key, _)| key.clone())
        .collect();
    let compiled: HashSet<_> = executables
        .iter()
        .map(|executable| executable.activation.clone())
        .collect();
    assert!(
        open_behind_a_whole_answer
            .iter()
            .any(|key| compiled.contains(&key.activation)),
        "code is made of a function whose call keeps an open target behind a whole answer"
    );
    for executable in &executables {
        let facts = world.executable_facts(executable).expect("compiled code has its facts");
        for &callsite in facts.callsites().keys() {
            let key = CallSiteKey {
                activation: executable.activation.clone(),
                callsite,
            };
            assert!(
                !open_behind_a_whole_answer.contains(&key),
                "settled code reads a target whose return was never concluded: {key:?}"
            );
        }
    }
}

/// The value one path gives is the whole return only when every other path is
/// proven never to give one. A path into a loop with no way out is; a path into
/// a function that never learned its answer is not, and the value beside it
/// must not hide that.
#[test]
fn a_value_beside_a_path_nobody_knows_is_not_the_whole_return() {
    let mut settled = Settled::of(VALUE_BESIDE_A_LOOP);
    let (spin, choose) = (settled.activation("spin", 1), settled.activation("choose", 1));
    let ok = settled.world.types_mut().atom_lit("ok");
    assert_eq!(
        settled.world.conclude_return(&settled.tel, &choose),
        Ok(ConcludedReturn::Value(ok))
    );

    settled.publish_unknown(&spin);

    let concluded = settled.world.conclude_return(&settled.tel, &choose);
    assert!(
        matches!(&concluded, Err(unanswered) if unanswered.activation.as_ref() == Some(&spin)),
        "the return of choose/1 stands on what spin/1 never learned: {concluded:?}"
    );
}

/// Settled code that calls a function takes what the call answers for all it
/// can answer, so a callee with a value and an open path beside it stops the
/// compile of its caller.
#[test]
fn a_call_whose_callee_has_a_value_and_an_open_path_is_not_compiled() {
    let mut settled = Settled::of(VALUE_BESIDE_A_LOOP);
    let (spin, outer) = (settled.activation("spin", 1), settled.activation("outer", 1));
    assert!(
        settled.build(),
        "a path into an endless loop compiles beside one that answers"
    );
    let diagnostics = Capture::new();
    diagnostics.install(&settled.tel, &["fz", "diag"]);
    settled.publish_unknown(&spin);

    let stopped = settled.derive_facts(outer);

    assert!(
        stopped.is_err(),
        "no code is made of a call that is only partly answered"
    );
    assert_incomplete_plan(
        &diagnostics,
        &["`outer/1`", "`spin/1` called with (int)", "unknown: clause_input_short"],
    );
}

/// What a return was concluded to be is said where the code is made of it:
/// once for each executable, not each time its producer has to wait.
#[test]
fn the_conclusion_about_a_return_is_said_once_for_each_executable() {
    let mut settled =
        Settled::of("def sum([]), do: 0\ndef sum([h | t]), do: h + sum(t)\ndef main(), do: sum([1, 2])\n");
    let concluded = settled.hear_conclusions();

    let executables = settled.build_executables();

    assert!(executables.len() > 1, "main/0 and sum/1 are both made");
    let concluded = concluded.borrow();
    assert_eq!(concluded.len(), executables.len());
    let named: HashSet<_> = concluded.iter().map(|(executable, _)| executable.clone()).collect();
    assert_eq!(named, executables);
}

/// One function of the loop that never learned its answer leaves the whole
/// loop open: what it did not learn may have been a way out. The answer names
/// that function and its reason, not the one that was asked.
#[test]
fn a_loop_with_a_function_that_never_learned_its_answer_is_not_proven() {
    let mut settled = Settled::of(MUTUAL_LOOP);
    let (spin, turn) = (settled.activation("spin", 1), settled.activation("turn", 1));
    settled.publish_unknown(&turn);

    assert_eq!(
        settled.world.conclude_return(&settled.tel, &spin),
        Err(Unanswered {
            activation: Some(turn),
            answer: Some(PathResult::Unknown(UnknownWhy::ClauseInputShort)),
        })
    );
}

/// What is concluded about a loop holds only while every function in it says
/// what it said. `main/0` never reads `turn/1`, so nothing tells `main/0` when
/// `turn/1` turns out not to know its answer; the question asked of `main/0`
/// again must find that out by itself.
#[test]
fn a_caller_of_a_loop_does_not_keep_a_proof_the_loop_no_longer_gives() {
    let mut settled = Settled::of(MUTUAL_LOOP);
    let (turn, main) = (settled.activation("turn", 1), settled.activation("main", 0));
    assert_eq!(settled.world.conclude_return(&settled.tel, &main), NO_BASE_CASE);

    settled.publish_unknown(&turn);

    assert_eq!(
        settled.world.conclude_return(&settled.tel, &main),
        Err(Unanswered {
            activation: Some(turn),
            answer: Some(PathResult::Unknown(UnknownWhy::ClauseInputShort)),
        })
    );
}

/// A proof stands on the answers and the calls of the functions it covers. An
/// analysis of one of them that finishes again made both anew, so the proof is
/// drawn anew too, whatever that analysis found. An analysis of any other
/// function leaves it standing.
#[test]
fn a_proof_stands_until_a_function_it_covers_is_analysed_again() {
    let mut settled = Settled::of(concat!(
        "def spin(x), do: turn(x)\n",
        "def turn(x), do: spin(x)\n",
        "def plain(x), do: x\n",
        "def main(), do: spin(plain(length([1])))\n",
    ));
    let (spin, turn) = (settled.activation("spin", 1), settled.activation("turn", 1));
    let plain = settled.activation("plain", 1);
    assert!(settled.build(), "an endless loop compiles");
    let proven = settled.hear_proofs();
    let proofs_of_spin = |settled: &mut Settled| {
        assert_eq!(settled.world.conclude_return(&settled.tel, &spin), NO_BASE_CASE);
        proven.borrow().iter().filter(|member| **member == spin).count()
    };
    assert_eq!(proofs_of_spin(&mut settled), 0, "building the program drew the proof");

    settled.analyse_again(&plain, None);
    assert_eq!(proofs_of_spin(&mut settled), 0, "the proof never looked at plain/1");

    settled.analyse_again(&turn, None);
    assert_eq!(proofs_of_spin(&mut settled), 1, "turn/1 was analysed again");
}

/// `again/1` calls `once/1` and then itself, and `once/1` may answer `:ok`.
/// The value `once/1` has does not give `again/1` one: `again/1` read it and
/// still had only itself to wait for.
#[test]
fn a_function_with_a_value_does_not_give_its_caller_a_base_case() {
    let mut settled = Settled::of(concat!(
        "def once(0), do: :ok\n",
        "def once(x), do: again(x)\n",
        "def again(x) do\n  once(x)\n  again(x)\nend\n",
        "def main(), do: again(length([1, 2]))\n",
    ));
    let again = settled.activation("again", 1);
    assert_eq!(settled.world.conclude_return(&settled.tel, &again), NO_BASE_CASE);
}

/// An activation nobody has analysed proves nothing by having no answer.
#[test]
fn an_activation_that_has_not_concluded_is_no_proof() {
    let mut settled = Settled::of("def main(), do: 1\n");
    let never_called = settled.activation("never_called", 1);
    assert_eq!(
        settled.world.conclude_return(&settled.tel, &never_called),
        Err(Unanswered {
            activation: Some(never_called),
            answer: None,
        })
    );
}

/// What is stored as unknown is read back as unknown. A caller of a callee
/// that never learned its answer does not know its own either, and must not
/// take the silence for a callee that never returns.
#[test]
fn a_caller_of_a_callee_that_never_learned_its_answer_does_not_know_its_own() {
    let mut settled = Settled::of("def spin(x), do: spin(x)\ndef main(), do: spin(0)\n");
    let (spin, main) = (settled.activation("spin", 1), settled.activation("main", 0));
    assert_eq!(settled.world.conclude_return(&settled.tel, &main), NO_BASE_CASE);

    settled.publish_unknown(&spin);
    settled
        .run(&Job::AnalyzeActivation(main.clone()))
        .expect("main is analysed again");

    assert_eq!(
        settled.world.activation_return(&main),
        Some(PathResult::Unknown(UnknownWhy::PartnerRead))
    );
}

/// Settled code never reads an unknown return. No known program leaves one, so
/// this publishes one by hand and guards the invariant itself: a call that
/// nobody can answer for stops the compile, and the error names the caller, the
/// function that never learned its answer, and the reason.
#[test]
fn an_unknown_return_that_reaches_settled_code_stops_the_compile_and_names_who_and_why() {
    let mut settled = Settled::of("def spin(x), do: spin(x)\ndef main(), do: spin(0)\n");
    let (spin, main) = (settled.activation("spin", 1), settled.activation("main", 0));
    assert!(settled.build(), "an endless loop compiles");
    let diagnostics = Capture::new();
    diagnostics.install(&settled.tel, &["fz", "diag"]);
    settled.publish_unknown(&spin);
    settled
        .run(&Job::AnalyzeActivation(main.clone()))
        .expect("main is analysed again");

    let stopped = settled.derive_facts(main);

    assert!(stopped.is_err(), "no code is made of a call nobody can answer for");
    assert_incomplete_plan(
        &diagnostics,
        &["`main/0`", "`spin/1` called with (int)", "unknown: clause_input_short"],
    );
}

/// The facts that code and layouts are made from hold a return somebody
/// concluded, so a function whose own return nobody knows has none, and no
/// layout or code is made of it. The unknown is again published by hand.
#[test]
fn a_function_that_never_learned_its_own_return_is_not_compiled() {
    let mut settled = Settled::of("def spin(x), do: spin(x)\ndef main(), do: spin(0)\n");
    let spin = settled.activation("spin", 1);
    assert!(settled.build(), "an endless loop compiles");
    let diagnostics = Capture::new();
    diagnostics.install(&settled.tel, &["fz", "diag"]);
    settled.publish_unknown(&spin);

    let stopped = settled.derive_facts(spin);

    assert!(stopped.is_err(), "no code is made of a return nobody knows");
    assert_incomplete_plan(
        &diagnostics,
        &[
            "the return of `spin/1` called with (int)",
            "unknown: clause_input_short",
        ],
    );
}

/// The compile stopped with the error for an unknown return, naming `parts`.
fn assert_incomplete_plan(diagnostics: &Capture, parts: &[&str]) {
    let event = diagnostics
        .last(&["fz", "diag", "error"])
        .expect("the compile says why it stopped");
    assert_eq!(metadata_str(&event, "code"), codes::ARTIFACT_INCOMPLETE_SEMANTIC_PLAN.0);
    let message = metadata_str(&event, "message");
    for part in parts {
        assert!(message.contains(part), "{message:?} names {part}");
    }
}

/// A return published as rows answers the join of its rows to every reader,
/// whether or not anyone has asked for that join before. A reader that is told
/// nothing stands, or that the return is still being derived, has been lied to.
#[test]
fn a_return_published_as_rows_is_read_whole_before_anyone_asked_for_it() {
    let mut settled = Settled::of("def pick(x), do: x\ndef main(), do: pick(1)\n");
    let int = settled.world.types_mut().int();
    let atom = settled.world.types_mut().atom_lit("answer");
    let key = settled.answering("pick", 1);
    // A new epoch: nothing stands, and nobody has read the whole yet.
    assert!(settled.world.activations.reset_return(&key));
    let rows = vec![
        (Rc::from([int].as_slice()), PathResult::Value(int)),
        (Rc::from([atom].as_slice()), PathResult::Value(atom)),
    ];
    // No reader listens here, so nothing asks for the join while publishing.
    ExecutionContext::new(&mut settled.world, &ConfiguredTelemetry::new())
        .publish_activation_return(&key, ReturnEvidence::Guarded(rows), std::collections::BTreeMap::new());
    let whole = settled.world.types_mut().union(int, atom);
    let shown = settled.world.types().display(&whole);
    let text = settled.world.return_text(&key);
    assert!(text.starts_with(&shown), "{text:?} shows {shown:?}");
    assert_eq!(
        settled.world.activation_return(&key),
        Some(PathResult::Value(whole)),
        "the rows' join is what stands"
    );
}
