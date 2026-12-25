//! When a missing return is a proof that there is none.

use super::*;
use crate::compiler2::drive::{ExecutionContext, ProductAddress};
use crate::compiler2::drive_harness::metadata_str;
use crate::compiler2::identity::{ExecutableNeed, RootId};
use crate::compiler2::product_drive::drive_retained_product;
use crate::compiler2::pull::{ProductKey, ProductScope, ProductSessions};
use crate::compiler2::semantic::ReturnEvidence;
use crate::compiler2::{ExecutableKey, ModuleId, jobs};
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
}

impl Settled {
    fn of(source: &str) -> Self {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        world.submit_code(Some("return_proof.fz".to_string()), source.to_string());
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        assert!(matches!(
            ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ));
        Self { tel, world, root }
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
            .materialized_executables()
            .map(|(executable, _)| executable.clone())
            .collect()
    }

    fn run(&mut self, job: &Job) -> Result<crate::compiler2::drive::JobEffects, fz_engine::FatalError> {
        jobs::run(&mut ExecutionContext::new(&mut self.world, &self.tel), job)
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

    /// The activations proven, from now on, to have no open path that ends.
    fn hear_proofs(&self) -> Heard<ActivationKey> {
        let proven = Heard::default();
        let heard = Rc::clone(&proven);
        self.tel.attach_raw_event1::<Vec<ActivationKey>, _>(
            &["fz", "compiler2", "return_type", "no_base_case"],
            move |_, _, _, members| heard.borrow_mut().extend(members.iter().cloned()),
        );
        proven
    }

    /// The analysis of `key` publishes that it could not type its input.
    fn publish_unknown(&mut self, key: &ActivationKey) {
        ExecutionContext::new(&mut self.world, &self.tel).publish_activation_return(
            key,
            ReturnEvidence::Whole(PathResult::Unknown(UnknownWhy::ClauseInputShort)),
        );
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

/// A proof follows the calls the last analysis of each function made. An
/// analysis that finishes again made its calls anew, so the proof is drawn anew
/// too, whatever that analysis found.
#[test]
fn a_proof_does_not_outlive_the_calls_it_followed() {
    let mut settled = Settled::of(MUTUAL_LOOP);
    let (spin, turn) = (settled.activation("spin", 1), settled.activation("turn", 1));
    assert!(settled.build(), "an endless loop compiles");
    settled.world.activations.forget_no_base_case();
    let proven = settled.hear_proofs();
    let times_proven = |key: &ActivationKey| proven.borrow().iter().filter(|member| *member == key).count();
    assert_eq!(settled.world.conclude_return(&settled.tel, &spin), NO_BASE_CASE);
    assert_eq!(settled.world.conclude_return(&settled.tel, &spin), NO_BASE_CASE);
    assert_eq!(times_proven(&spin), 1, "nothing ran in between");

    let analysis = Job::AnalyzeActivation(turn);
    let effects = crate::compiler2::drive::JobEffects {
        outputs: settled.world.job_outputs(&analysis),
        ..Default::default()
    };
    settled.world.complete_job(analysis, effects);

    assert_eq!(settled.world.conclude_return(&settled.tel, &spin), NO_BASE_CASE);
    assert_eq!(times_proven(&spin), 2, "turn/1 was analysed again");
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
