use super::*;
use crate::compiler2::drive::ExecutionContext;
use crate::compiler2::drive_harness::{capture_semantic_walks, concluded_value};
use crate::compiler2::dump::DumpStage;
use crate::compiler2::types::TypeVarId;
use crate::compiler2::{CodeSubmission, Compiler2, ExecutableKey, ExecutableNeed, RootId, RootSubmission};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::fast_hash::HashSet;
use crate::ground_value::GroundValue;
use crate::telemetry::ConfiguredTelemetry;
use fz_engine::DriveOutcome;
use std::cell::RefCell;
use std::rc::Rc;

/// Every `Job::AnalyzeActivation` span started during a drive, recorded
/// through the same production telemetry the scheduler itself emits.
struct JobStarts(Rc<RefCell<Vec<Job>>>);

impl JobStarts {
    fn install(tel: &ConfiguredTelemetry) -> Self {
        let starts = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&starts);
        tel.attach_raw_span2_0::<Job, crate::compiler2::JobStartCause, _, _, _>(
            &["fz", "compiler2", "job"],
            move |_, _, _, job, _| sink.borrow_mut().push(job.clone()),
            |_, _, _, _| {},
            |_, _, _, _| {},
        );
        Self(starts)
    }

    /// How many times any activation of `function` was analysed. A
    /// zero-arity function has exactly one activation, so counting by
    /// function identity here is the same as counting by activation key.
    fn count_function(&self, function: FunctionId) -> usize {
        self.0
            .borrow()
            .iter()
            .filter(|job| matches!(job, Job::AnalyzeActivation(key) if key.function == function))
            .count()
    }

    /// Every activation of `function` this drive ever started analysing,
    /// found by job identity rather than by guessing the function's
    /// argument types.
    fn activations(&self, function: FunctionId) -> HashSet<ActivationKey> {
        self.0
            .borrow()
            .iter()
            .filter_map(|job| match job {
                Job::AnalyzeActivation(key) if key.function == function => Some(key.clone()),
                _ => None,
            })
            .collect()
    }
}

#[test]
fn analyze_activation_preserves_real_rows_without_publishing_their_cartesian_blend() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("correlated_callee_contributions.fz".to_string()),
        r#"
def sink(n, a, b), do: if n == 0, do: 0, else: sink(n - 1, a, b)
def relay(n, a, b), do: if n == 0, do: sink(n, a, b), else: relay(n - 1, a, b)
def main(), do: {relay(0, [1], [:left]), relay(0, [:right], [2])}
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));

    let int = world.types_mut().int();
    let left = world.types_mut().atom_lit("left");
    let right = world.types_mut().atom_lit("right");
    let ints = world.types_mut().non_empty_list(int);
    let lefts = world.types_mut().non_empty_list(left);
    let rights = world.types_mut().non_empty_list(right);
    let rows = [vec![int, ints, lefts], vec![int, rights, ints]];
    let relay = world.reference_function(ModuleId::GLOBAL, "relay", 3);
    let sink = world.reference_function(ModuleId::GLOBAL, "sink", 3);
    let relay_activation = world.activation_key(root, relay, &rows[0]);
    let sink_activation = world.activation_key(root, sink, &rows[0]);
    assert_eq!(relay_activation, world.activation_key(root, relay, &rows[1]));
    assert_eq!(sink_activation, world.activation_key(root, sink, &rows[1]));

    let effects = analyze_activation(&mut world, &tel, &relay_activation)
        .expect("the real relay analysis should conclude with both correlated rows");
    let sink_rows = effects
        .activation_input_contributions
        .iter()
        .filter(|(key, _)| key == &sink_activation)
        .map(|(_, input)| input.columns.clone())
        .collect::<Vec<_>>();
    assert_eq!(
        sink_rows.len(),
        rows.len(),
        "a shared callee key must receive only the two walked rows, never their column-wise blend: {sink_rows:?}"
    );
    for row in &rows {
        assert!(sink_rows.contains(row), "every real caller row must survive coalescing");
    }
    world.complete_job(Job::AnalyzeActivation(relay_activation), effects);
    let published = world
        .activation_input_alternatives(&sink_activation)
        .expect("the conclusion should publish the callee's real evidence");
    assert_eq!(published.rows().len(), rows.len());
    for row in &rows {
        assert!(published.rows().iter().any(|published| published.columns() == row));
    }
}

#[test]
fn analyze_activation_emits_each_exact_callee_input_once_per_publisher() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("activation_contribution_owners.fz".to_string()),
        r#"
def sink(value), do: if value == :recur, do: sink(value), else: 0
def other(_value), do: 0

def first() do
  sink([1])
  sink([1])
  other([1])
  sink([:ok])
end

def second(), do: sink([1])

def main() do
  first()
  second()
end
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(
        matches!(ExecutionContext::new(&mut world, &tel).drive(), DriveOutcome::Resolved),
        "the production semantic pipeline should settle the ownership fixture",
    );

    let int = world.types_mut().int();
    let atom = world.types_mut().atom_lit("ok");
    let int_list = world.types_mut().non_empty_list(int);
    let atom_list = world.types_mut().non_empty_list(atom);
    let first = world.reference_function(ModuleId::GLOBAL, "first", 0);
    let second = world.reference_function(ModuleId::GLOBAL, "second", 0);
    let sink = world.reference_function(ModuleId::GLOBAL, "sink", 1);
    let other = world.reference_function(ModuleId::GLOBAL, "other", 1);
    let first_activation = world.activation_key(root, first, &[]);
    let second_activation = world.activation_key(root, second, &[]);
    let sink_activation = world.activation_key(root, sink, &[int_list]);
    let other_activation = world.activation_key(root, other, &[int_list]);
    // `sink` forwards its argument into `==`, which asks whether an operand
    // is a number, so the two element types stay apart in `sink`'s key.
    let sink_atom_activation = world.activation_key(root, sink, &[atom_list]);

    let first_effects = analyze_activation(&mut world, &tel, &first_activation)
        .expect("the actual AnalyzeActivation job should conclude");
    assert_eq!(
        contributed_columns(&first_effects),
        vec![
            (sink_activation.clone(), vec![int_list]),
            (other_activation, vec![int_list]),
            (sink_atom_activation, vec![atom_list]),
        ],
        "the emission boundary should remove only the repeated key+row and preserve first-observed order",
    );

    let first_job = Job::AnalyzeActivation(first_activation.clone());
    let second_job = Job::AnalyzeActivation(second_activation.clone());
    world.complete_job(first_job.clone(), first_effects);
    let LoweredBody::Clauses {
        clauses,
        entries,
        generated,
        value_count,
        ..
    } = (*world.lowered_body(first)).clone();

    let withdrawn = entries
        .into_iter()
        .map(|entry| LoweredEntry {
            steps: Vec::new(),
            tail: LoweredTail::Unreachable,
            ..entry
        })
        .collect();
    let replacement = LoweredBody::clauses(clauses, withdrawn, generated, value_count);
    assert!(world.define_lowered_body(first, replacement));
    world.complete_job(
        Job::LowerFunction(first),
        JobEffects {
            outputs: vec![FactKey::LoweredBody(first)],
            changed: vec![FactKey::LoweredBody(first)],
            ..JobEffects::default()
        },
    );
    assert!(
        world.work_graph.rebased(&first_job),
        "a shifted body should rebase its AnalyzeActivation publisher",
    );
    let withdrawn_effects = analyze_activation(&mut world, &tel, &first_activation)
        .expect("the rebased AnalyzeActivation job should conclude from its replacement body");
    assert!(
        withdrawn_effects.activation_input_contributions.is_empty(),
        "the replacement body reaches no callee contributions",
    );
    world.complete_job(first_job.clone(), withdrawn_effects);

    let second_effects = analyze_activation(&mut world, &tel, &second_activation)
        .expect("the second actual AnalyzeActivation job should conclude after the first rebases");
    assert_eq!(
        contributed_columns(&second_effects),
        vec![(sink_activation.clone(), vec![int_list])],
        "another AnalyzeActivation publisher must retain ownership of the same exact contribution",
    );
    world.complete_job(second_job.clone(), second_effects);

    let shared_activation = FactKey::Activation(sink_activation.clone());
    let shared_inputs = FactKey::ActivationInputs(sink_activation);
    assert!(
        !world.job_outputs(&first_job).contains(&shared_activation)
            && world.job_outputs(&second_job).contains(&shared_activation)
            && world.job_outputs(&second_job).contains(&shared_inputs),
        "with the rebased publisher withdrawn, the second publisher should independently keep the shared activation and its input contribution",
    );
    assert!(world.has_fact(&shared_activation) && world.has_fact(&shared_inputs));
}

/// The three answers a closure callee can give, and why they are three and
/// not two.
///
/// A call is dead when nothing can arrive in its callee slot. The empty type
/// has no members; a bare type variable has no runtime representation, so an
/// activation keyed with one there is a specialization for an argument no
/// caller can ever supply. Both are *evidence* — the call never happens, so
/// its result is the empty type.
///
/// A callable that merely carries a variable is the third answer and must
/// stay distinct: `(int) -> a` is a perfectly representable value whose
/// analysis is simply pending. Widening the death test to "has variables"
/// would declare live calls dead. Widening it the other way — back to `any`
/// — is the fz-f98.17 defect (fz-f98.18).
#[test]
fn only_an_uninhabitable_callee_makes_a_call_dead() {
    let mut types = Types::new();
    let never = types.none();
    let int = types.int();
    let alpha = types.param_alpha(0);
    let carries_a_var = types.arrow(&[int], alpha);

    assert!(
        callee_has_no_inhabitants(&types, never),
        "no value inhabits the empty type, so the call never happens",
    );
    assert!(
        callee_has_no_inhabitants(&types, alpha),
        "a bare type variable has no runtime representation, so nothing can be passed in that slot",
    );
    assert!(
        !callee_has_no_inhabitants(&types, carries_a_var),
        "a callable carrying an un-instantiated result is still a real pointer: absence of \
             analysis, not absence of values",
    );
}

/// `LoweredStep::FieldAccess` asks the shared field lookup for `.value` on a
/// resource the same way it asks for any map field. The lookup must answer
/// the resource's payload type rather than falling back to `any`.
#[test]
fn field_access_on_a_resource_types_as_its_payload() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("resource_value_field_access.fz".to_string()),
        r#"
extern "C" defp opaque_handle() :: resource(c_pointer)

def main() do
  r = opaque_handle()
  r.value
end
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));

    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let main_activation = world.activation_key(root, main, &[]);
    let c_pointer = world.types_mut().c_pointer();
    assert_eq!(
        world.activation_return_evidence(&main_activation),
        Some(PathResult::Value(c_pointer)),
        "opaque_handle() is resource(c_pointer), so r.value should type as c_pointer, not any",
    );
}

/// `Enumerable.slice(map)` returns `{:ok, n, slicer}` where `slicer` is an
/// uncalled closure: its surface still carries a free variable for its
/// argument and its result. The caller reads that closure, not the `any` the
/// callback's spec declares for the field.
#[test]
fn a_protocol_return_keeps_the_type_of_an_uncalled_closure_it_carries() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("map_enumerable_slice.fz".to_string()),
        r#"
def main() do
  map = %{1 => :one, 2 => :two}
  Enumerable.slice(map)
end
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));

    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let main_activation = world.activation_key(root, main, &[]);
    let returned = concluded_value(&mut world, &main_activation);

    let tag = world.types_mut().tuple_field_type(&returned, 0);
    let count = world.types_mut().tuple_field_type(&returned, 1);
    let slicer = world.types_mut().tuple_field_type(&returned, 2);
    let ok = world.types_mut().atom_lit("ok");
    let int = world.types_mut().int();
    let any = world.types_mut().any();

    assert!(
        world.types().is_equivalent(&tag, &ok),
        "the tuple's first field should still tag the result :ok",
    );
    assert!(
        world.types().is_equivalent(&count, &int),
        "the tuple's second field should still type as the map's entry count",
    );
    assert!(
        world.types().has_vars(&slicer),
        "the slicer closure is never called here, so its surface still carries a free variable",
    );
    assert!(
        !world.types().is_equivalent(&slicer, &any),
        "the caller reads the closure the body returned, not the any its spec declares",
    );
}

#[test]
fn direct_and_closure_results_keep_their_own_types_until_both_are_read() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("delivery.fz".into()),
        r#"
def first(), do: :first
def main() do
  tag = first()
  id = fn x -> x end
  n = id.(42)
  {tag, n}
end
"#
        .into(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let activation = world.activation_key(root, main, &[]);
    let returned = concluded_value(&mut world, &activation);
    let tag = world.types_mut().tuple_field_type(&returned, 0);
    let number = world.types_mut().tuple_field_type(&returned, 1);
    let first = world.types_mut().atom_lit("first");
    let int = world.types_mut().int();
    assert!(world.types().is_equivalent(&tag, &first));
    assert!(world.types().is_equivalent(&number, &int));
}

/// The first pass sends all the calls. The second reads their concluded
/// returns together, however many independent callees there are.
#[test]
fn independent_literal_callees_settle_main_in_two_analyses() {
    for callee_count in [2usize, 4, 8] {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut source = String::new();
        for i in 0..callee_count {
            source.push_str(&format!("def callee_{i}(), do: {i}\n"));
        }
        source.push_str("def main() do\n");
        for i in 0..callee_count {
            source.push_str(&format!("  callee_{i}()\n"));
        }
        source.push_str("  :done\nend\n");
        world.submit_code(Some(format!("independent_{callee_count}.fz")), source);
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let starts = JobStarts::install(&tel);

        assert!(
            matches!(ExecutionContext::new(&mut world, &tel).drive(), DriveOutcome::Resolved),
            "{callee_count} independent callees should settle",
        );
        let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
        let main_activation = world.activation_key(root, main, &[]);
        let done = world.types_mut().atom_lit("done");
        assert_eq!(
            world.activation_return_evidence(&main_activation),
            Some(PathResult::Value(done))
        );
        assert_eq!(
            starts.count_function(main),
            2,
            "{callee_count} independent callees must still cost main/0 exactly two analyses",
        );
    }
}

/// `a/1`'s return climbs through many revisions as it recurses, but
/// `main/0` waits for it to conclude and reads it exactly once, so
/// main/0's analysis count stays at two regardless of how many
/// revisions a/1's return takes to settle.
#[test]
fn recursive_callee_still_settles_main_in_two_analyses() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("recursive_callee_return.fz".to_string()),
        r#"
def a(0), do: :end
def a(n), do: {n, a(n - 1)}
def main() do
  a(3)
  :done
end
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let starts = JobStarts::install(&tel);

    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let main_activation = world.activation_key(root, main, &[]);
    let done = world.types_mut().atom_lit("done");
    assert_eq!(concluded_value(&mut world, &main_activation), done);
    assert_eq!(
        starts.count_function(main),
        2,
        "a/1's climb must not re-run main/0 once for every one of its revisions",
    );
}

/// `spin/1` only ever calls itself, so its return is a bottom that never
/// rises, and nothing can ever arrive at the call that follows it. `g/1`
/// sequences a call to `spin/1` and then one to `h/0`, so h/0 can never
/// run and the compiled program must carry no executable for it.
#[test]
fn a_call_that_never_returns_strands_the_call_that_follows_it() {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("call_that_never_returns.fz".to_string()),
        text: r#"
def spin(x), do: spin(x)
def h(), do: :reached
def g(x) do
  spin(x)
  h()
end
def main(), do: g(0)
"#
        .to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let (program, _) = compiler
        .drive_root_to_dump_stage(root, DumpStage::Backend)
        .unwrap_or_else(|error| panic!("the backend product should settle: {error}"));

    let h = compiler.world_mut().reference_function(ModuleId::GLOBAL, "h", 0);
    assert!(
        !program
            .executables()
            .iter()
            .any(|executable| executable.key.activation.function == h),
        "a call that follows a call that never returns can never run, so h/0 must not reach the backend",
    );
}

/// `ping/1` and `pong/1` hand off to each other on every non-base call, so
/// each reads the other's return as a partner — its current value, not a
/// one-time concluded read. The fixpoint this reaches is small (`:done`
/// however many hand-offs it takes), and reaching it at all is the point:
/// a partner cycle must still settle, not stall as a standing wait on
/// itself.
#[test]
fn mutual_recursion_still_climbs_as_partners() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("ping_pong_partners.fz".to_string()),
        r#"
def ping(n), do: if n == 0, do: :done, else: pong(n - 1)
def pong(n), do: if n == 0, do: :done, else: ping(n - 1)
def main(), do: ping(5)
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(
        matches!(ExecutionContext::new(&mut world, &tel).drive(), DriveOutcome::Resolved),
        "two functions reading each other's return as partners must still reach a fixpoint",
    );

    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let main_activation = world.activation_key(root, main, &[]);
    let done = world.types_mut().atom_lit("done");
    assert_eq!(
        concluded_value(&mut world, &main_activation),
        done,
        "ping and pong only ever hand off to :done, however many times they call each other",
    );
}

/// `val/1`'s first clause calls `arr/2`, whose call back into `val/1` has
/// not settled the first time around, so an unknown absorbs the return:
/// val/1 must publish nothing while any of its call sites still waits,
/// never the answer from its other, already-settled clauses.
#[test]
fn a_return_is_never_published_from_a_subset_of_call_sites_while_others_wait() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("s3.fz".to_string()),
        r#"
def val(<<"[", r :: binary>>), do: arr(r, [])
def val(<<"{", r :: binary>>), do: {:ok, Map.put(%{}, "k", 1), r}
def val(<<"t", r :: binary>>), do: {:ok, true, r}
def val(b), do: {:error, b}
def arr(<<"]", r :: binary>>, acc), do: {:ok, acc, r}
def arr(b, acc), do: item(val(b), acc)
def item({:ok, v, r}, acc), do: arr(r, [v | acc])
def item(other, _acc), do: other
def main() do
  dbg(val("[t,[t]]"))
end
"#
        .to_string(),
    );
    world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let starts = JobStarts::install(&tel);
    let revisions = crate::compiler2::drive_harness::RevisionCapture::install(&tel);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));

    let val = world.reference_function(ModuleId::GLOBAL, "val", 1);
    let val_activations = starts.activations(val);
    assert!(
        !val_activations.is_empty(),
        "val/1 should have been analysed at least once"
    );
    for activation in val_activations {
        assert_eq!(
            revisions.contents(&FactKey::ReturnType(activation)),
            3,
            "val/1 publishes its return at its measured revisions -- the typed map union is \
             climbed to its fixed point -- never from a subset of its clauses while arr/2's \
             call back into it is still pending",
        );
    }
}

/// The plan each `case` an activation reached is left with, beside the plan it
/// started as: how many questions it still asks, whether it can still miss,
/// and whether it is the shared plan itself.
fn case_plans(world: &mut World, starts: &JobStarts, name: &str, arity: usize) -> Vec<(usize, bool, bool)> {
    let function = world.reference_function(ModuleId::GLOBAL, name, arity);
    let lowered = world.lowered_body(function);
    let LoweredBody::Clauses { entries, .. } = &*lowered;
    let mut plans = Vec::new();
    for activation in starts.activations(function) {
        let analysis = world
            .activation_analysis(&activation)
            .unwrap_or_else(|| panic!("{name}/{arity} should have a settled analysis"));
        for (entry, trimmed) in &analysis.trimmed.cases {
            let LoweredTail::Dispatch { dispatch, .. } = &entries[entry.as_u32() as usize].tail else {
                panic!("a trimmed case plan names a dispatch entry");
            };
            plans.push((
                trimmed.graph.test_count(),
                trimmed.can_fail(),
                Rc::ptr_eq(trimmed, &dispatch.plan),
            ));
        }
    }
    plans
}

fn driven_cases(source: &str) -> (World, JobStarts) {
    let tel = ConfiguredTelemetry::new();
    let starts = JobStarts::install(&tel);
    let mut world = World::new();
    world.submit_code(Some("trimmed_plans.fz".to_string()), source.to_string());
    world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    (world, starts)
}

/// `and`, `or` and `not` of operands that have to run lower to a `case` on a
/// boolean, and the hand-written
/// exhaustive `case` is the same shape. A boolean-typed subject leaves one
/// question for runtime -- is it `true` -- and answers the other, so the plan
/// it runs asks one question and cannot fail. A subject that might be anything
/// keeps the plan it was given.
#[test]
fn a_boolean_subject_leaves_one_question_and_no_miss() {
    let (mut world, starts) = driven_cases(
        r#"
def either(a), do: rem(a, 2) == 1 or rem(a, 2) == 0
def both(a), do: rem(a, 2) == 1 and rem(a, 2) == 0
def negated(a), do: not (rem(a, 2) == 1)
def exhaustive(a) do
  case rem(a, 2) == 1 do
    true -> false
    false -> true
  end
end
def undecided(a) do
  case a do
    true -> 1
    false -> 2
  end
end
def main() do
  {either(Enum.at([1, 2], 0)), both(Enum.at([1, 2], 0)), negated(Enum.at([1, 2], 0)),
   exhaustive(Enum.at([1, 2], 0)), undecided(receive do m -> m end)}
end
"#,
    );
    for name in ["either", "both", "negated", "exhaustive"] {
        assert_eq!(
            case_plans(&mut world, &starts, name, 1),
            [(1, false, false)],
            "{name}/1: of a boolean's two tests `equal(true)` is still asked and `equal(false)` is answered, \
             so the plan it runs cannot miss"
        );
    }
    assert_eq!(
        case_plans(&mut world, &starts, "undecided", 1),
        [(2, true, true)],
        "a subject that might be anything keeps both tests and its miss, as the very plan it was lowered to"
    );
}

/// The entry plan an activation runs, with the questions it still asks
/// listed root first, and whether it can still end with no clause.
fn entry_plan_of(world: &mut World, starts: &JobStarts, name: &str, arity: usize) -> Rc<PatternDispatchPlan<Ty>> {
    let function = world.reference_function(ModuleId::GLOBAL, name, arity);
    let activations = starts.activations(function);
    assert_eq!(activations.len(), 1, "{name}/{arity} is analysed at one activation");
    let activation = activations.into_iter().next().expect("one activation");
    world
        .activation_analysis(&activation)
        .unwrap_or_else(|| panic!("{name}/{arity} should have a settled analysis"))
        .trimmed
        .entry
        .clone()
        .expect("a function with a body has an entry plan")
}

/// A tuple parameter whose second field is told apart by `false` and `true`
/// is three questions: is it a pair, is the field `false`, is it `true`. A
/// caller that passes a pair whose second field is a boolean answers the first
/// and last, and the clause selection is left asking `false` alone, with
/// nothing to fall to.
#[test]
fn a_function_clause_plan_keeps_only_the_questions_its_inputs_leave() {
    use crate::dispatch_matrix::{ComparisonValue, DispatchNode, Region};

    let (mut world, starts) = driven_cases(
        r#"
def unwrap({v, false}), do: v
def unwrap({v, true}), do: v + 1
def main(), do: unwrap({length([1, 2]), Enum.at([1, 2], 0) == 1})
"#,
    );
    let plan = entry_plan_of(&mut world, &starts, "unwrap", 1);

    assert_eq!(plan.graph.test_count(), 1, "only the field's `false` remains to ask");
    assert!(
        !plan.can_fail(),
        "a boolean field is `false` or `true`: no clause is missed"
    );
    let Some(DispatchNode::Test {
        predicate,
        on_match,
        on_miss,
    }) = plan.graph.node(plan.graph.root)
    else {
        panic!("the root is the one question left");
    };
    assert!(
        matches!(&predicate.region, Region::Equal(ComparisonValue::Const(value)) if *value == crate::ground_value::GroundValue::Bool(false)),
        "the question left is whether the field is `false`: {:?}",
        predicate.region
    );
    let outcome = |node| match plan.graph.node(node) {
        Some(DispatchNode::Outcome { outcome, .. }) => outcome.0,
        other => panic!("a kept child is a clause: {other:?}"),
    };
    assert_eq!(
        (outcome(on_match.target), outcome(on_miss.target)),
        (0, 1),
        "`false` selects the first clause and anything else the second"
    );
}

/// `[]` and `[h | t]` are two questions about one list. A list known to have
/// an element answers both, so no question is left and the clause is chosen
/// by the call alone.
#[test]
fn a_list_known_to_have_a_head_selects_its_clause_without_asking() {
    let (mut world, starts) = driven_cases(
        r#"
def first([]), do: 0
def first([h | _]), do: h
def main(), do: first([Enum.at([1, 2], 0)])
"#,
    );
    let plan = entry_plan_of(&mut world, &starts, "first", 1);

    assert!(
        plan.is_direct_outcome(),
        "a non-empty list needs no question to find its clause"
    );
    assert!(!plan.can_fail());
}

const SPEC_NARROWS_NOTHING: &str = r#"
@spec f(integer) :: integer
@spec f(float) :: integer
def f(x) when is_integer(x), do: x + 1
def f(x) when is_float(x), do: 0
"#;

/// The one activation of `f/1` the program reached, as its input types.
fn only_activation_inputs(world: &mut World, starts: &JobStarts) -> Vec<Ty> {
    let function = world.reference_function(ModuleId::GLOBAL, "f", 1);
    let activations = starts.activations(function);
    assert_eq!(activations.len(), 1, "f/1 is analysed at one activation");
    let activation = activations.into_iter().next().expect("one activation");
    activation
        .type_inputs(world.types())
        .expect("f/1 is no cycle member, so its key states every type")
        .to_vec()
}

/// A spec describes what a callee accepts; it does not tell the callee what
/// its caller holds. A caller that holds `any` keys the callee under `any`,
/// so the callee keeps the arm of last resort that a value outside the spec
/// reaches.
#[test]
fn a_spec_does_not_narrow_the_any_a_caller_holds_into_its_callees_key() {
    let (mut world, starts) = driven_cases(&format!(
        "{SPEC_NARROWS_NOTHING}\ndef main(), do: f(receive do m -> m end)\n"
    ));
    let any = world.types_mut().any();
    let inputs = only_activation_inputs(&mut world, &starts);
    assert!(
        inputs.len() == 1 && world.types().is_equivalent(&inputs[0], &any),
        "f/1 is keyed on what the caller holds (any), not on the spec's domain: {inputs:?}"
    );
    let plan = entry_plan_of(&mut world, &starts, "f", 1);
    assert!(plan.can_fail(), "a callee keyed on any keeps its arm of last resort");
}

/// The arm of last resort is still trimmed where the caller's own types prove
/// no clause is missed: the spec changed nothing for a caller that knows what
/// it holds.
#[test]
fn a_caller_that_knows_its_argument_still_trims_the_callees_arm_of_last_resort() {
    let (mut world, starts) = driven_cases(&format!("{SPEC_NARROWS_NOTHING}\ndef main(), do: f(length([1, 2]))\n"));
    let int = world.types_mut().int();
    let inputs = only_activation_inputs(&mut world, &starts);
    assert!(
        inputs.len() == 1 && world.types().is_equivalent(&inputs[0], &int),
        "f/1 is keyed on the integer the caller holds: {inputs:?}"
    );
    let plan = entry_plan_of(&mut world, &starts, "f", 1);
    assert!(!plan.can_fail(), "an integer argument cannot miss a clause");
}

/// A caller that holds a function of no arguments or a function of one holds
/// both, whatever the callee's spec accepts. The spec instantiates the member
/// it can; the other stays in the callee's key, so the callee still tests
/// what it was handed.
#[test]
fn a_spec_does_not_drop_the_closure_it_cannot_accept_from_its_callees_key() {
    let (mut world, starts) = driven_cases(
        r#"
@spec f((-> any)) :: any
def f(g), do: g
def pick(1), do: fn -> :ok end
def pick(_), do: fn x -> x end
def main(), do: f(pick(receive do m -> m end))
"#,
    );
    let inputs = only_activation_inputs(&mut world, &starts);
    let arities = world
        .types_mut()
        .callable_clauses(&inputs[0])
        .expect("f/1 is keyed on a callable")
        .iter()
        .map(|clause| clause.args.len())
        .collect::<Vec<_>>();
    assert!(
        arities.contains(&0) && arities.contains(&1),
        "f/1 is keyed on both closures the caller may hold, found arities {arities:?}"
    );
}

/// The member a contract's parameter instantiates and the member it cannot
/// are told apart one at a time: the first takes the parameter's types, the
/// second is kept as the caller holds it.
#[test]
fn instantiate_open_inputs_keeps_the_member_of_a_callable_union_the_arrow_cannot_instantiate() {
    let mut world = World::new();
    let any = world.types_mut().any();
    let nullary = world.types_mut().closure_lit(ClosureTarget(7), vec![], 0);
    let unary = world.types_mut().closure_lit(ClosureTarget(8), vec![], 1);
    let observed = world.types_mut().union(nullary, unary);
    let surface = world.types_mut().arrow(&[], any);

    let refined = instantiate_open_inputs(&mut world, vec![observed], [[surface].as_slice()].into_iter());

    assert!(
        world.types().is_subtype(&unary, &refined[0]),
        "the one-argument closure is still in the column"
    );
    let instantiated = world.types_mut().intersect(nullary, surface);
    let expected = world.types_mut().union(instantiated, unary);
    assert_eq!(
        refined,
        vec![expected],
        "the zero-argument closure took the parameter's types and nothing else changed"
    );
}

/// A list whose elements are closures is a runtime shape. The closure arrow
/// variables belong to each closure, so a contract whose parameter is
/// `list(a)` has nothing to refine the column with, and the observed list
/// keeps its elements. Meeting the closure with the spec variable `a` is the
/// empty type, which is what once collapsed the column to the empty list.
#[test]
fn instantiate_open_inputs_keeps_a_list_of_closures() {
    let mut world = World::new();
    let closure = world.types_mut().closure_lit(ClosureTarget(7), vec![], 1);
    let observed = world.types_mut().list(closure);
    let spec_var = world.types_mut().type_var(TypeVarId(0));
    let surface = world.types_mut().list(spec_var);

    let refined = instantiate_open_inputs(&mut world, vec![observed], [[surface].as_slice()].into_iter());

    assert_eq!(refined, vec![observed]);
}

/// A callable column is the one open column a contract refines: the lambda
/// passed to `make_resource(42, fn x -> ... end)` takes its parameter type from
/// the contract's arrow.
#[test]
fn instantiate_open_inputs_refines_a_callable_column_by_the_contract_arrow() {
    let mut world = World::new();
    let int = world.types_mut().int();
    let nil = world.types_mut().nil();
    let closure = world.types_mut().closure_lit(ClosureTarget(7), vec![], 1);
    let surface = world.types_mut().arrow(&[int], nil);

    let refined = instantiate_open_inputs(&mut world, vec![closure], [[surface].as_slice()].into_iter());

    assert_ne!(
        refined,
        vec![closure],
        "the callable column takes the contract's parameter types"
    );
    let clause = world
        .types_mut()
        .callable_clauses(&refined[0])
        .expect("a refined callable column is still callable")
        .remove(0);
    assert!(world.types().is_integer(&clause.args[0]));
}

/// A protocol call whose receiver is `any` could reach any implementation, so
/// the callsite waits on every overlapping implementation's definition before
/// it resolves, including when an arm it already matches (the stream's) is
/// defined. A `Map.put` result is typed `any` by its spec, and reducing it
/// through a stream must still compile the `Map` implementation the runtime
/// value needs.
#[test]
fn an_any_receiver_waits_on_every_overlapping_impl_provider_even_when_an_arm_matches() {
    use crate::compiler2::drive::DependencyKey;
    use crate::compiler2::world::JobCompletion;
    use crate::modules::identity::ModuleName;

    let tel = ConfiguredTelemetry::new();
    let awaited: Rc<RefCell<HashSet<ModuleId>>> = Rc::default();
    let observed = Rc::clone(&awaited);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _world, completion| {
            if !matches!(completion.job, Job::AnalyzeActivation(_)) {
                return;
            }
            for blocked in &completion.step.blocked {
                if let DependencyKey::Fact(FactKey::ModuleDefined(module)) = blocked.fact() {
                    observed.borrow_mut().insert(*module);
                }
            }
        },
    );

    let mut world = World::new();
    world.submit_code(
        Some("wide_receiver.fz".to_string()),
        "def main(), do: Enum.to_list(Stream.map(Map.put(%{}, 1, 1), &(&1)))\n".to_string(),
    );
    world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));

    let enumerable = world.reference_module(ModuleName::parse_dotted("Enumerable").unwrap());
    let providers = world.protocol_impl_providers(enumerable);
    let awaited = awaited.borrow();
    for target_name in ["Map", "List", "Range"] {
        let provider = providers
            .iter()
            .find(|(target, _)| {
                world
                    .module_name(*target)
                    .is_some_and(|name| name.to_string() == target_name)
            })
            .unwrap_or_else(|| panic!("Enumerable has a provider for {target_name}"))
            .1;
        assert!(
            awaited.contains(&provider),
            "the callsite never waited on the Enumerable.{target_name} implementation's definition"
        );
    }
}

/// The values a protocol call's receiver allows beyond its implementations are
/// what it raises for: none for a receiver the implementations cover, some for
/// one they do not.
#[test]
fn a_receiver_reaches_beyond_the_implementations_only_where_they_leave_values_over() {
    let mut types = Types::new();
    let (int, float, any) = (types.int(), types.float(), types.any());
    let int_or_float = types.union(int, float);

    assert!(
        !reaches_beyond(&mut types, int, int),
        "an exact implementation covers it"
    );
    assert!(
        !reaches_beyond(&mut types, int, int_or_float),
        "a wider implementation covers it"
    );
    assert!(!reaches_beyond(&mut types, int_or_float, int_or_float));
    assert!(reaches_beyond(&mut types, int_or_float, int), "floats are left over");
    assert!(
        reaches_beyond(&mut types, any, int_or_float),
        "anything else is left over"
    );
}

fn executables_of(
    settled: &mut crate::compiler2::drive_harness::Settled,
    name: &str,
    arity: u64,
) -> Vec<ExecutableKey> {
    let function = settled.function(name, arity);
    let root = settled.root();
    settled
        .compiler_mut()
        .product_executable_inventory(root)
        .expect("the program settles")
        .into_iter()
        .filter(|executable| executable.activation.function == function)
        .collect()
}

#[test]
fn a_cycle_is_compiled_as_one_activation_per_member_and_the_non_entry_member_names_its_entry() {
    let mut settled = crate::compiler2::drive_harness::Drive::fixture(1350).settle();
    let entry = settled.function("cont", 3);

    let cont = executables_of(&mut settled, "cont", 3);
    let step = executables_of(&mut settled, "step", 3);

    assert_eq!(
        cont.len(),
        1,
        "the entry's calls back into it stay on its own key: {cont:?}"
    );
    assert_eq!(
        cont[0].activation.seat, None,
        "an entry activation is not entered by another"
    );
    assert_eq!(step.len(), 1, "the member the entry calls is one activation: {step:?}");
    assert_eq!(
        step[0].activation.seat.map(|seat| seat.entry.0),
        Some(entry),
        "the member the entry calls carries the activation that entered the cycle"
    );
    assert_eq!(
        step[0].activation.seat.map(|seat| seat.entry.1),
        Some(cont[0].activation.arrow)
    );
}

#[test]
fn the_non_entry_member_of_a_cycle_keeps_supplied_slots_in_its_seat_and_no_any_for_them() {
    let mut settled = crate::compiler2::drive_harness::Drive::fixture(1350).settle();
    let step = executables_of(&mut settled, "step", 3);
    let activation = &step[0].activation;
    let seat = activation.seat.expect("the member the entry calls holds a seat");
    let types = settled.compiler_mut().types_mut_for_test();
    let any = types.any();

    assert!(
        !seat.supplied.is_empty(),
        "the cycle supplies at least one slot of the member"
    );
    for slot in 0..activation.input_len(types) {
        match activation.slot(types, slot) {
            crate::compiler2::KeySlot::Supplied => {
                assert!(seat.supplied.contains(slot));
                let alpha = types.param_alpha(slot);
                assert_eq!(
                    types.arrow_params(&activation.arrow)[slot],
                    alpha,
                    "a supplied slot holds its address variable"
                );
            }
            crate::compiler2::KeySlot::Type(ty) => {
                assert!(!seat.supplied.contains(slot));
                assert_ne!(ty, any, "a kept slot of this program states a real type");
            }
        }
    }
}

#[test]
fn two_entries_into_one_cycle_keep_their_activations_apart() {
    let mut settled = crate::compiler2::drive_harness::Drive::fixture(1348).settle();

    let steps = executables_of(&mut settled, "reduce_step", 6);
    let entries: HashSet<_> = steps.iter().map(|step| step.activation.seat).collect();

    assert!(
        steps.len() > 1 && entries.len() == steps.len(),
        "three seeds of three shapes enter the reduce cycle three times, and each chain is keyed by its own entry: {steps:?}"
    );
}

/// A closure argument is a known column: its own arrow variables are what the
/// contract instantiates, so it stays beside a wrong argument. An `any` or a
/// bare unsolved variable is a value nobody knows, and is widened to `any`.
#[test]
fn a_closure_column_is_known_and_an_any_or_unsolved_column_is_widened_to_any() {
    let mut world = World::new();
    let types = world.types_mut();
    let atom = types.atom();
    let int = types.int();
    let alpha = types.param_alpha(0);
    let closure = types.arrow(&[alpha], alpha);
    let any = types.any();

    assert_eq!(
        widen_unknown_columns(types, &[atom, closure]),
        None,
        "an atom beside a closure is a known row the spec can refuse",
    );
    assert_eq!(
        widen_unknown_columns(types, &[any, closure]),
        Some(vec![any, closure]),
        "an `any` column is unknown, closure or not",
    );
    assert_eq!(
        widen_unknown_columns(types, &[alpha, int]),
        Some(vec![any, int]),
        "a bare unsolved variable is an unknown column",
    );
}

fn violation() -> Diagnostic {
    Diagnostic::error(codes::SPEC_VIOLATION, "spec".to_string(), crate::source::Span::DUMMY)
}

/// Runs `analyze_paths` over one path per entry of `verdicts`: `true` is a path
/// the callee's spec refuses and so claims a fault, `false` one it admits.
/// Answers how many claims the clause stands behind.
fn claims_over_paths(verdicts: &[bool]) -> usize {
    let mut world = World::new();
    let function = world.reference_function(ModuleId::GLOBAL, "f", 0);
    let mut uses = UseCollector::new(Job::DeriveStaticReach(function));
    let joins = CallJoins::default();
    let mut walk = SemanticWalk::new(&mut uses, &joins);
    let paths = vec![Vec::new(); verdicts.len()];
    let mut verdicts = verdicts.iter().copied();
    analyze_paths(&mut world, &mut walk, paths, |_, walk, _| {
        if verdicts.next() == Some(true) {
            walk.claims.reject();
        }
        Ok(PathResult::NO_PATH)
    })
    .expect("a claim does not stop the walk");
    walk.claims.selected.len()
}

#[test]
fn a_call_refused_on_only_one_path_into_a_clause_claims_nothing() {
    assert_eq!(
        claims_over_paths(&[true, false]),
        0,
        "a path that admits the call keeps the clause"
    );
    assert_eq!(
        claims_over_paths(&[false, true]),
        0,
        "the order of the paths does not matter"
    );
}

#[test]
fn a_call_refused_on_every_path_into_a_clause_is_claimed() {
    assert_eq!(claims_over_paths(&[true, true]), 2);
    assert_eq!(claims_over_paths(&[true]), 1, "a lone path is judged alone");
}

#[test]
fn a_failure_that_is_not_a_spec_refusal_stops_the_walk_whatever_the_other_paths_say() {
    let mut world = World::new();
    let function = world.reference_function(ModuleId::GLOBAL, "f", 0);
    let mut uses = UseCollector::new(Job::DeriveStaticReach(function));
    let joins = CallJoins::default();
    let mut walk = SemanticWalk::new(&mut uses, &joins);
    let paths = vec![Vec::new(), Vec::new()];
    let mut seen = 0;
    let verdict = analyze_paths(&mut world, &mut walk, paths, |_, _, _| {
        seen += 1;
        if seen == 1 {
            Ok(PathResult::NO_PATH)
        } else {
            Err(WalkStop::failed(violation()))
        }
    });
    assert!(matches!(verdict, Err(WalkStop::Failed(_))));
}

fn reaching(target: &ActivationKey, verdict: Verdict) -> Alternative {
    Alternative {
        function: target.function,
        activation: Some(target.clone()),
        verdict,
    }
}

fn rejected_at(claim: usize) -> Verdict {
    Verdict::Rejected(vec![Rejection {
        claim,
        refused: Refused {
            diagnostic: violation(),
            partial: false,
        },
    }])
}

#[test]
fn scopes_that_reach_one_target_fold_into_one_alternative_that_any_scope_admits() {
    let fixture = SupersessionFixture::new();
    let mut reached = vec![reaching(&fixture.old, rejected_at(0))];

    merge_reached(
        &mut reached,
        vec![
            reaching(&fixture.old, Verdict::Admitted),
            reaching(&fixture.new, rejected_at(1)),
        ],
    );

    assert_eq!(reached.len(), 2, "a target reached again is one alternative, not two");
    assert!(
        matches!(reached[0].verdict, Verdict::Admitted),
        "the scope that admits the first target admits it"
    );
    assert!(
        matches!(reached[1].verdict, Verdict::Rejected(_)),
        "a target only rejecting scopes reached stays rejected"
    );
}

#[test]
fn a_call_that_may_answer_without_naming_a_target_holds_its_verdicts_though_nothing_rejects_it() {
    let fixture = SupersessionFixture::new();
    let mut emission = fixture.emission(0, fixture.naming(&fixture.old));
    emission.reached = vec![reaching(&fixture.old, Verdict::Admitted)];
    assert!(
        emission.verdicts(&[]).is_none(),
        "a call every target of which is named and admitted has nothing to prove"
    );

    emission.answers_unnamed = true;
    let verdicts = emission
        .verdicts(&[])
        .expect("the unnamed answer is an alternative the proof must count");
    assert!(verdicts.answers_unnamed);
}

#[test]
fn a_call_holds_a_rejection_only_while_some_surviving_path_claims_it() {
    let fixture = SupersessionFixture::new();
    let mut emission = fixture.emission(0, fixture.naming(&fixture.old));
    emission.reached = vec![reaching(&fixture.old, rejected_at(4))];

    assert!(
        emission
            .verdicts(&[4])
            .is_some_and(|verdicts| verdicts.rejection(fixture.old.function, Some(&fixture.old)).is_some()),
        "a claim a path stands behind keeps the rejection"
    );
    assert!(
        emission.verdicts(&[1, 2]).is_none(),
        "a rejection no surviving path claimed is no rejection"
    );
}

/// One activation `caller` with a callee function and two activations of it,
/// the previous answers of its callsites stored in the world.
struct SupersessionFixture {
    world: World,
    caller: ActivationKey,
    old: ActivationKey,
    new: ActivationKey,
}

impl SupersessionFixture {
    fn new() -> Self {
        let mut world = World::new();
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let callee = world.reference_function(ModuleId::GLOBAL, "callee", 1);
        let int = world.types_mut().int();
        let float = world.types_mut().float();
        let caller = ActivationKey::from_inputs(root, world.root_function(root), &[], world.types_mut());
        let old = ActivationKey::from_inputs(root, callee, &[int], world.types_mut());
        let new = ActivationKey::from_inputs(root, callee, &[float], world.types_mut());
        Self {
            world,
            caller,
            old,
            new,
        }
    }

    fn callsite(&self, id: u32) -> CallSiteKey {
        CallSiteKey {
            activation: self.caller.clone(),
            callsite: crate::compiler2::body::CallSiteId::from_u32(id),
        }
    }

    fn naming(&self, target: &ActivationKey) -> CallSiteAnswer {
        CallSiteAnswer::Resolved(CallSiteSummary {
            targets: vec![CallTargetSummary {
                narrowed: false,
                callee: crate::compiler2::semantic::SelectedCallee::Function(target.function),
                selector: None,
                surface_inputs: Vec::new(),
                activation: Some(target.clone()),
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty: PathResult::Unknown(UnknownWhy::PartnerRead),
            }],
            return_ty: PathResult::Unknown(UnknownWhy::PartnerRead),
            last_resort: None,
        })
    }

    /// The previous analysis answered callsite `id` with `target`.
    fn previously(&mut self, id: u32, target: &ActivationKey) {
        let resolution = self.naming(target);
        self.world.define_callsite_summary(self.callsite(id), resolution);
    }

    /// The previous analysis resolved exactly these callsites.
    fn previously_resolved(&mut self, ids: &[u32]) {
        self.world.define_activation_analysis(
            &self.caller,
            ActivationAnalysis {
                input_rows: Vec::new(),
                entry_reachability: crate::compiler2::semantic::EntryReachability::new(Vec::new()),
                clause_outcomes: Default::default(),
                trimmed: Default::default(),
                reachable_entries: Vec::new(),
                unreachable_call_tails: Vec::new(),
                unanswered_callsites: Vec::new(),
                callsites: ids
                    .iter()
                    .map(|id| crate::compiler2::body::CallSiteId::from_u32(*id))
                    .collect(),
                value_types: crate::compiler2::ValueMap::for_values(0),
            },
        );
    }

    fn emission(&self, id: u32, resolution: CallSiteAnswer) -> CallEmission {
        CallEmission {
            key: self.callsite(id),
            resolution,
            activations: Vec::new(),
            answers_unnamed: false,
            reached: Vec::new(),
        }
    }

    /// A row that names no target and answers `returned`.
    fn unnamed_row(&self, id: u32, returned: Ty) -> CallEmission {
        unresolved_call(self.callsite(id), PathResult::Value(returned))
    }

    /// A row that names `target` and returns `returned`.
    fn named_row(&self, id: u32, returned: Ty) -> CallEmission {
        let CallSiteAnswer::Resolved(mut summary) = self.naming(&self.old) else {
            unreachable!("naming resolves");
        };
        summary.return_ty = PathResult::Value(returned);
        self.emission(id, CallSiteAnswer::Resolved(summary))
    }

    fn superseded(&self, calls: &[CallEmission]) -> Vec<ActivationKey> {
        superseded_activations(&self.world, &self.caller, calls)
    }
}

/// A callsite the walk still reaches and now resolves to another activation
/// has stopped calling the old one: that is knowledge, so the old one is
/// superseded.
#[test]
fn a_resolved_callsite_that_now_names_another_activation_supersedes_the_old_one() {
    let mut fixture = SupersessionFixture::new();
    fixture.previously(1, &fixture.old.clone());
    fixture.previously_resolved(&[1]);
    let now = fixture.emission(1, fixture.naming(&fixture.new));

    assert_eq!(fixture.superseded(&[now]), vec![fixture.old.clone()]);
}

/// Unresolved is the lattice bottom: it says "not nameable yet", not "calls
/// nothing", so the callee the callsite last named stands.
#[test]
fn an_unresolved_callsite_supersedes_nothing() {
    let mut fixture = SupersessionFixture::new();
    fixture.previously(1, &fixture.old.clone());
    fixture.previously_resolved(&[1]);
    let now = unresolved_call(fixture.callsite(1), PathResult::Unknown(UnknownWhy::Awaited));

    assert_eq!(fixture.superseded(&[now]), Vec::<ActivationKey>::new());
}

/// A callsite the walk no longer reaches says nothing, and its silence covers
/// the callee another callsite has just stopped naming.
#[test]
fn a_callee_a_silent_callsite_last_named_is_not_superseded() {
    let mut fixture = SupersessionFixture::new();
    fixture.previously(1, &fixture.old.clone());
    fixture.previously(2, &fixture.old.clone());
    fixture.previously_resolved(&[1, 2]);
    let now = fixture.emission(1, fixture.naming(&fixture.new));

    assert_eq!(fixture.superseded(&[now]), Vec::<ActivationKey>::new());
}

/// A callee another reached callsite still names is not superseded by the one
/// that moved away from it.
#[test]
fn a_callee_a_resolved_callsite_still_names_is_not_superseded() {
    let mut fixture = SupersessionFixture::new();
    fixture.previously(1, &fixture.old.clone());
    fixture.previously(2, &fixture.old.clone());
    fixture.previously_resolved(&[1, 2]);
    let moved = fixture.emission(1, fixture.naming(&fixture.new));
    let stayed = fixture.emission(2, fixture.naming(&fixture.old));

    assert_eq!(fixture.superseded(&[moved, stayed]), Vec::<ActivationKey>::new());
}

/// An activation whose last caller stops calling it is retired, not run: its
/// job concludes without reading its body, no derivation or read is charged to
/// it, the contribution it made to its own callee leaves with it, and the
/// callee, now unclaimed in turn, is retired the same way.
#[test]
fn an_activation_that_loses_its_last_claimant_is_retired_without_running() {
    let tel = ConfiguredTelemetry::new();
    let retirements = Rc::new(RefCell::new(Vec::new()));
    let seen = Rc::clone(&retirements);
    tel.attach_raw_event2::<World, crate::compiler2::JobRetirement, _>(
        &["fz", "compiler2", "job", "retired"],
        move |_, _, _, _, retirement| {
            seen.borrow_mut()
                .push((retirement.job.clone(), retirement.ground.name()))
        },
    );
    let mut world = World::new();
    world.submit_code(
        Some("retired_chain.fz".to_string()),
        r#"
def leaf(_value), do: 0
def middle(value), do: leaf(value)
def top(), do: middle([1])
def main(), do: top()
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let int = world.types_mut().int();
    let int_list = world.types_mut().non_empty_list(int);
    let [top, middle, leaf] = ["top", "middle", "leaf"].map(|name| {
        let arity = usize::from(name != "top");
        world.reference_function(ModuleId::GLOBAL, name, arity)
    });
    let top_activation = world.activation_key(root, top, &[]);
    let middle_activation = world.activation_key(root, middle, &[int_list]);
    let leaf_activation = world.activation_key(root, leaf, &[int_list]);
    for activation in [&middle_activation, &leaf_activation] {
        assert!(
            world.has_fact(&FactKey::Activation(activation.clone())),
            "{activation:?} is claimed while its caller still calls it",
        );
    }

    // `top` is re-analysed against a body that calls nothing.
    let LoweredBody::Clauses {
        clauses,
        entries,
        generated,
        value_count,
        ..
    } = (*world.lowered_body(top)).clone();
    let silent = entries
        .into_iter()
        .map(|entry| LoweredEntry {
            steps: Vec::new(),
            tail: LoweredTail::Unreachable,
            ..entry
        })
        .collect();
    assert!(world.define_lowered_body(top, LoweredBody::clauses(clauses, silent, generated, value_count)));
    world.complete_job(
        Job::LowerFunction(top),
        JobEffects {
            outputs: vec![FactKey::LoweredBody(top)],
            changed: vec![FactKey::LoweredBody(top)],
            ..JobEffects::default()
        },
    );
    let top_effects = analyze_activation(&mut world, &tel, &top_activation).expect("top concludes on its new body");
    ExecutionContext::new(&mut world, &tel).complete_job(Job::AnalyzeActivation(top_activation), top_effects);
    assert!(
        !world.has_fact(&FactKey::Activation(middle_activation.clone())),
        "nothing calls middle any more",
    );
    assert!(retirements.borrow().is_empty(), "no job has been retired yet");

    let retire = |world: &mut World, activation: &ActivationKey| {
        let job = Job::AnalyzeActivation(activation.clone());
        let effects = crate::compiler2::jobs::run(&mut ExecutionContext::new(world, &tel), &job)
            .expect("an unclaimed activation concludes");
        assert!(effects.retired, "{job:?} concludes without running its body");
        ExecutionContext::new(world, &tel).complete_job(job, effects)
    };
    let middle_completion = retire(&mut world, &middle_activation);
    assert_eq!(
        (middle_completion.derivations, middle_completion.reads_handed),
        (0, 0),
        "a retirement is neither a derivation nor a read served to a body",
    );
    assert!(
        !world.has_fact(&FactKey::ActivationInputs(leaf_activation.clone()))
            && !world.has_fact(&FactKey::Activation(leaf_activation.clone())),
        "the row middle fed leaf leaves with middle, and with it the claim on leaf",
    );
    let gates = crate::compiler2::jobs::executable_facts::derive_executable_facts_gates(
        &world,
        &ExecutableKey {
            activation: leaf_activation.clone(),
            need: ExecutableNeed::Value,
        },
    );
    assert_eq!(
        gates.first(),
        Some(&FactKey::Activation(leaf_activation.clone())),
        "whoever needs leaf's body now asks for its claim before its analysis",
    );
    let leaf_completion = retire(&mut world, &leaf_activation);
    assert_eq!((leaf_completion.derivations, leaf_completion.reads_handed), (0, 0));
    assert_eq!(
        *retirements.borrow(),
        vec![
            (Job::AnalyzeActivation(middle_activation), "unclaimed_activation"),
            (Job::AnalyzeActivation(leaf_activation), "unclaimed_activation"),
        ],
        "each retirement is reported once, with its ground",
    );
}

/// A callsite reached down a row that names its target and a row that names
/// none is one edge whose return is what both rows answer, in whichever order
/// the rows arrive.
#[test]
fn an_unnamed_row_and_a_named_row_merge_to_the_join_of_both_returns() {
    let mut fixture = SupersessionFixture::new();
    let binary = fixture.world.types_mut().str_t();
    let int = fixture.world.types_mut().int();
    let both = fixture.world.types_mut().union(binary, int);

    for named_first in [true, false] {
        let (named, unnamed) = (fixture.named_row(1, binary), fixture.unnamed_row(1, int));
        let (mut current, observed) = if named_first {
            (named, unnamed)
        } else {
            (unnamed, named)
        };
        merge_call_emission(&mut fixture.world, &mut current, observed).expect("rows merge");

        let CallSiteAnswer::Resolved(summary) = current.resolution else {
            panic!("a named row resolves the callsite (named first: {named_first})");
        };
        assert_eq!(summary.return_ty, PathResult::Value(both), "named first: {named_first}");
    }
}

/// A callsite whose every row names no target stays unresolved, and still says
/// what its rows answer.
#[test]
fn rows_that_all_name_no_target_leave_the_callsite_unresolved() {
    let mut fixture = SupersessionFixture::new();
    let int = fixture.world.types_mut().int();
    let (mut current, observed) = (fixture.unnamed_row(1, int), fixture.unnamed_row(1, int));
    merge_call_emission(&mut fixture.world, &mut current, observed).expect("rows merge");

    assert_eq!(current.resolution, CallSiteAnswer::Unresolved(PathResult::Value(int)));
}

/// Two callees shaped like `Kernel.elem/2`: a first clause that forwards its
/// parameters to a `reads: :field` extern (declared `extern "C"` because only
/// library code may declare an `fz` one; analysis never calls it) behind a run-time guard, and a last
/// clause for everything else. `raises_otherwise/2` raises there;
/// `answers_otherwise/2` answers a binary.
const FORWARDING_READERS: &str = r#"
extern "C" defp read_field(stored_value, integer) :: stored_value, reads: :field

@spec pair() :: {integer, binary}
def pair(), do: {1, "a"}

def raises_otherwise(t, i) when is_tuple(t) and is_integer(i) and i >= 0 and i < tuple_size(t), do: read_field(t, i)
def raises_otherwise(_, _), do: raise(ArgumentError)

def answers_otherwise(t, i) when is_tuple(t) and is_integer(i) and i >= 0 and i < tuple_size(t), do: read_field(t, i)
def answers_otherwise(_, _), do: "elsewhere"

def one_based(i, t) when is_tuple(t) and is_integer(i) and i >= 1 and i <= tuple_size(t), do: read_field(t, i - 1)
def one_based(_, _), do: raise(ArgumentError)

def one_based_answering(i, t) when is_tuple(t) and is_integer(i) and i >= 1 and i <= tuple_size(t), do: read_field(t, i - 1)
def one_based_answering(_, _), do: "elsewhere"

def narrowed(), do: raises_otherwise(pair(), 0)
def not_narrowed(), do: answers_otherwise(pair(), 0)
def narrowed_one_based(), do: one_based(1, pair())
def not_narrowed_one_based(), do: one_based_answering(1, pair())
def narrowed_module_value(), do: :erlang.element(1, pair())
def main(), do: {narrowed(), not_narrowed(), narrowed_one_based(), not_narrowed_one_based(), narrowed_module_value()}
"#;

/// What the one activation of the zero-arity `name` answers.
fn answer_of(world: &mut World, starts: &JobStarts, name: &str) -> Ty {
    let function = world.reference_function(ModuleId::GLOBAL, name, 0);
    let activations = starts.activations(function);
    assert_eq!(activations.len(), 1, "{name}/0 is analysed at one activation");
    let activation = activations.into_iter().next().expect("one activation");
    concluded_value(world, &activation)
}

/// A call with a constant index holds the one field it names when the callee
/// forwards to a `reads: :field` extern and every other clause only raises.
#[test]
fn a_constant_index_narrows_a_read_whose_other_clauses_only_raise() {
    let (mut world, starts) = driven_cases(FORWARDING_READERS);
    let int = world.types_mut().int();
    let answer = answer_of(&mut world, &starts, "narrowed");
    assert!(
        world.types().is_equivalent(&answer, &int),
        "field 0 of {{integer, binary}} is an integer, not the union of its fields",
    );
}

/// The narrowing drops what the field is not, which is only sound when no other
/// clause can answer a value: a callee whose other clause answers one keeps
/// the extern's union plus that answer.
#[test]
fn a_constant_index_does_not_narrow_a_read_whose_other_clause_answers() {
    let (mut world, starts) = driven_cases(FORWARDING_READERS);
    let binary = world.types_mut().bitstring();
    let answer = answer_of(&mut world, &starts, "not_narrowed");
    let int = world.types_mut().int();
    assert!(
        !world.types().is_equivalent(&answer, &int),
        "a clause that answers a binary keeps the binary in the call's answer",
    );
    let meet = world.types_mut().intersect(answer, binary);
    assert!(
        !world.types().is_empty(&meet),
        "the answer still admits the binary the other clause returns",
    );
}

/// A forwarder that shifts its index by a constant before the extern reads
/// (`read_field(t, i - 1)`) holds the field the shifted index names: written
/// index 1 reads field 0.
#[test]
fn a_constant_index_narrows_through_a_forwarder_that_shifts_it_by_a_constant() {
    let (mut world, starts) = driven_cases(FORWARDING_READERS);
    let int = world.types_mut().int();
    let answer = answer_of(&mut world, &starts, "narrowed_one_based");
    assert!(
        world.types().is_equivalent(&answer, &int),
        "index 1 through `i - 1` is field 0 of {{integer, binary}}, an integer",
    );
}

/// The shift does not loosen the soundness condition: a clause that answers a
/// value beside the forwarding one keeps the extern's union.
#[test]
fn a_shifted_forwarder_whose_other_clause_answers_is_not_narrowed() {
    let (mut world, starts) = driven_cases(FORWARDING_READERS);
    let int = world.types_mut().int();
    let answer = answer_of(&mut world, &starts, "not_narrowed_one_based");
    assert!(
        !world.types().is_equivalent(&answer, &int),
        "a clause that answers a binary keeps the binary in the call's answer",
    );
}

/// A call written as a module value, `:erlang.element(1, t)`, reaches one
/// function, and narrows as a call by name does.
#[test]
fn a_call_written_as_a_module_value_narrows_as_a_call_by_name_does() {
    let (mut world, starts) = driven_cases(FORWARDING_READERS);
    let int = world.types_mut().int();
    let answer = answer_of(&mut world, &starts, "narrowed_module_value");
    assert!(
        world.types().is_equivalent(&answer, &int),
        "field 0 of {{integer, binary}} through :erlang.element/2 is an integer",
    );
}

/// A forwarder whose other clause gives no value of its own: it calls back
/// into `loop_back/1`, which calls the forwarder again. While the cycle is
/// still open, that clause has given nothing yet and is open.
const OPEN_OTHERWISE: &str = r#"
extern "C" defp read_field(stored_value, integer) :: stored_value, reads: :field

@spec pair() :: {integer, binary}
def pair(), do: {1, "a"}

def loops_otherwise(t, i) when is_tuple(t) and is_integer(i) and i >= 0 and i < tuple_size(t), do: read_field(t, i)
def loops_otherwise(t, _), do: loop_back(t)

def loop_back(t), do: loops_otherwise(t, 0)

def reads_while_open(), do: loops_otherwise(pair(), 0)
def main(), do: reads_while_open()
"#;

/// What each forwarded read found the callee's other clauses give, in the
/// order the reads ran.
fn forwarded_read_outcomes(source: &str) -> Vec<String> {
    let tel = ConfiguredTelemetry::new();
    let reads = crate::telemetry::Capture::new();
    reads.install(&tel, &["fz", "compiler2", "semantic", "forwarded_read"]);
    let mut world = World::new();
    world.submit_code(Some("forwarded_reads.fz".to_string()), source.to_string());
    world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    reads
        .events()
        .iter()
        .map(|event| match event.metadata.get("other_clauses") {
            Some(crate::telemetry::Value::Str(outcome)) => outcome.to_string(),
            other => panic!("a forwarded read says what the other clauses give, not {other:?}"),
        })
        .collect()
}

/// An open clause has given no value only so far: what it gives waits on an
/// answer nobody has yet, so a read through its callee is not narrowed.
#[test]
fn a_forwarded_read_takes_an_open_clause_as_one_that_may_answer() {
    let outcomes = forwarded_read_outcomes(OPEN_OTHERWISE);
    assert!(
        outcomes.iter().any(|outcome| outcome == "open"),
        "the read runs while `loop_back/1` has answered nothing yet: {outcomes:?}"
    );
    assert!(
        !outcomes.iter().any(|outcome| outcome == "silent"),
        "no read takes the clause for one that gives nothing: {outcomes:?}"
    );
}

/// The reads the narrowing tests rely on see what their names say: a clause
/// that only raises is silent, and one that answers a binary answers.
#[test]
fn a_forwarded_read_sees_a_raising_clause_as_silent_and_an_answering_one_as_answering() {
    let outcomes = forwarded_read_outcomes(FORWARDING_READERS);
    assert!(outcomes.iter().any(|outcome| outcome == "silent"), "{outcomes:?}");
    assert!(outcomes.iter().any(|outcome| outcome == "answers"), "{outcomes:?}");
}

/// The activation and the typed columns of each contribution, in the order
/// the analysis emitted them.
fn contributed_columns(effects: &JobEffects) -> Vec<(ActivationKey, Vec<Ty>)> {
    effects
        .activation_input_contributions
        .iter()
        .map(|(key, input)| (key.clone(), input.columns.clone()))
        .collect()
}

fn callback_driver(
    tel: ConfiguredTelemetry,
    definition: &str,
) -> (Compiler2<ConfiguredTelemetry>, crate::compiler2::RootId) {
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("caller.fz".into()),
        text: format!("{definition}\ndef visit(f), do: f.(1)\ndef main(), do: visit(&value/1)"),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    (compiler, root)
}

#[test]
fn a_callback_caller_tracks_the_return_across_edits_without_reading_the_body() {
    use crate::compiler2::JobCompletion;
    let tel = ConfiguredTelemetry::new();
    let reads = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&reads);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, world, completion| {
            let Job::AnalyzeActivation(key) = &completion.job else {
                return;
            };
            if world.function_ref(key.function).is_named("visit") {
                observed.borrow_mut().extend(
                    world
                        .work_graph
                        .reads(&completion.job)
                        .filter_map(|usage| usage.fact().fact().cloned()),
                );
            }
        },
    );

    let answer = |compiler: &mut Compiler2<ConfiguredTelemetry>, root| match compiler.drive() {
        DriveOutcome::Resolved => {
            let world = compiler.world_mut();
            let main = world.reference_function(ModuleId::GLOBAL, "main", 0);
            let key = world.activation_key(root, main, &[]);
            let ty = concluded_value(world, &key);
            Some(world.types().display(&ty))
        }
        DriveOutcome::Fatal { .. } => None,
        other => panic!("unexpected drive outcome: {other:?}"),
    };
    let (mut retained, root) = callback_driver(tel, "def value(x), do: x");
    let initial = answer(&mut retained, root).expect("identity returns its argument");
    for (body, expected) in [(":changed", Some(":changed")), ("map_size(1)", None)] {
        retained.submit_code(CodeSubmission {
            name: Some("edit.fz".into()),
            text: format!("def value(x), do: {body}\n"),
        });
        let (mut fresh, fresh_root) = callback_driver(ConfiguredTelemetry::new(), &format!("def value(x), do: {body}"));
        let rebuilt = answer(&mut fresh, fresh_root);
        assert_ne!(rebuilt.as_ref(), Some(&initial));
        assert_eq!(answer(&mut retained, root), rebuilt, "callback body {body}");
        assert_eq!(rebuilt.as_deref(), expected, "callback body {body}");
    }
    let function = retained.world_mut().reference_function(ModuleId::GLOBAL, "value", 1);
    let reads = reads.borrow();
    assert!(
        reads
            .iter()
            .any(|fact| matches!(fact, FactKey::ReturnType(key) if key.function == function))
    );
    assert!(
        !reads.contains(&FactKey::LoweredBody(function)),
        "the caller consumes the callback's answer"
    );
}

#[test]
fn adding_a_spec_to_a_callback_rechecks_its_existing_caller() {
    const CHECKED: &str = "@spec value(atom()) :: integer()\ndef value(_x), do: 7\n";
    let rejects_call = |mut compiler: Compiler2<ConfiguredTelemetry>| {
        let diagnostics = crate::telemetry::Capture::new();
        diagnostics.install(compiler.telemetry(), &["fz", "diag"]);
        assert!(matches!(compiler.drive(), DriveOutcome::Fatal { .. }));
        assert!(diagnostics.events().iter().any(|event| {
            event
                .diagnostic
                .as_ref()
                .is_some_and(|d| d.code == codes::SPEC_VIOLATION)
        }));
    };
    rejects_call(callback_driver(ConfiguredTelemetry::new(), CHECKED).0);
    let (mut retained, _) = callback_driver(ConfiguredTelemetry::new(), "def value(_x), do: 7");
    assert!(matches!(retained.drive(), DriveOutcome::Resolved));
    let edit = retained.submit_code(CodeSubmission {
        name: Some("new_spec.fz".into()),
        text: CHECKED.into(),
    });
    // Every product waits for its submissions' declarations
    // (`World::submissions_checked`); a bare drive has to ask.
    retained.demand(Job::CheckDeclarations(edit));
    rejects_call(retained);
}

/// One call whose callback is any of ten functions, none lowered yet, is one
/// row with a union of ten callbacks. Waiting for their bodies reads each
/// body with its callback's cycle fact, and no wait pays again for the
/// callbacks whose bodies it already asked for.
#[test]
fn a_call_over_many_callbacks_waits_for_each_body_without_rereading_the_earlier_ones() {
    let tel = ConfiguredTelemetry::new();
    let blocked_reads = Rc::new(RefCell::new(HashMap::default()));
    let observed = Rc::clone(&blocked_reads);
    tel.attach_raw_event2::<World, crate::compiler2::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, world, completion| {
            let Job::AnalyzeActivation(key) = &completion.job else {
                return;
            };
            if !world.function_ref(key.function).is_named("map_list") {
                return;
            }
            for blocked in &completion.step.blocked {
                if let Some(FactKey::LoweredBody(callback)) = blocked.fact().fact() {
                    let asks_for_cycle = completion.step.blocked.iter().any(|usage| {
                        matches!(usage.fact().fact(), Some(FactKey::Recursive(function)) if function == callback)
                    });
                    observed
                        .borrow_mut()
                        .insert(*callback, (completion.reads_handed, asks_for_cycle));
                }
            }
        },
    );
    let mut source = String::from("defmodule Probe do\n");
    for n in 1..=10 {
        source.push_str(&format!("def f{n}(x), do: x\n"));
    }
    let callbacks = (1..=10)
        .map(|n| format!("&Probe.f{n}/1"))
        .collect::<Vec<_>>()
        .join(", ");
    source.push_str(&format!(
        "end\ndef main() do\n  xs = Enum.map(System.argv(), fn x -> {{x}} end)\n  length(Enum.reduce([{callbacks}], xs, fn f, acc -> Enum.map(acc, f) end))\nend\n"
    ));
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("many_callbacks.fz".into()),
        text: source,
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(0));
    let world = compiler.world_mut();
    let probe = world.reference_module(ModuleName::parse_dotted("Probe").unwrap());
    let callbacks = (1..=10)
        .map(|n| world.reference_function(probe, format!("f{n}"), 1))
        .collect::<Vec<_>>();
    let reads = blocked_reads.borrow();
    let waits = callbacks
        .iter()
        .map(|callback| *reads.get(callback).expect("map_list waits for every callback's body"))
        .collect::<Vec<_>>();
    assert!(
        waits.iter().all(|(_, asks_for_cycle)| *asks_for_cycle),
        "a tuple argument needs its callback's cycle fact in the same wait as its body: {reads:?}"
    );
    assert!(
        waits.iter().all(|(handed, _)| *handed == waits[0].0),
        "each missing body costs the reads the first one did, not the earlier callbacks' again: {reads:?}"
    );
}

/// What one `fz.compiler2.semantic.walk` event says about the walk's answer.
#[derive(Debug, Clone, PartialEq, Eq)]
struct WalkAnswer {
    function_id: u64,
    kind: String,
    why: String,
    withheld: bool,
}

/// A drive of one program: where it ended and every walk answer it published,
/// in order, read from the production telemetry event.
struct WalkRun {
    world: World,
    root: RootId,
    resolved: bool,
    answers: Vec<WalkAnswer>,
}

fn run_walk(source: &str) -> WalkRun {
    let tel = ConfiguredTelemetry::new();
    let capture = crate::telemetry::Capture::new();
    capture_semantic_walks(&tel, &capture);
    let mut world = World::new();
    world.submit_code(Some("walk_answers.fz".to_string()), source.to_string());
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let resolved = matches!(ExecutionContext::new(&mut world, &tel).drive(), DriveOutcome::Resolved);
    let text = |event: &crate::telemetry::capture::OwnedEvent, key: &str| match event.metadata.get(key) {
        Some(crate::telemetry::Value::Str(text)) => text.to_string(),
        other => panic!("walk event carries a string {key}, not {other:?}"),
    };
    let answers = capture
        .events()
        .iter()
        .map(|event| WalkAnswer {
            function_id: match event.metadata.get("function_id") {
                Some(crate::telemetry::Value::U64(id)) => *id,
                other => panic!("walk event carries a function_id, not {other:?}"),
            },
            kind: text(event, "return_kind"),
            why: text(event, "return_why"),
            withheld: matches!(
                event.metadata.get("return_withheld"),
                Some(crate::telemetry::Value::Bool(true))
            ),
        })
        .collect();
    WalkRun {
        world,
        root,
        resolved,
        answers,
    }
}

/// A program that settles, and the answers its walks published.
fn walk_answers(source: &str) -> (World, Vec<WalkAnswer>) {
    let run = run_walk(source);
    assert!(run.resolved, "the program settles");
    (run.world, run.answers)
}

/// The answer the walk concluded with for `function`: its last event.
fn last_answer(answers: &[WalkAnswer], function: FunctionId) -> &WalkAnswer {
    answers
        .iter()
        .rev()
        .find(|answer| answer.function_id == u64::from(function.as_u32()))
        .unwrap_or_else(|| panic!("the walk of {function:?} publishes an answer"))
}

/// A body that returns a value answers `value`, with no reason attached.
#[test]
fn a_function_that_returns_a_value_publishes_value() {
    let (mut world, answers) = walk_answers("def one(), do: 1\ndef main(), do: one()\n");
    let one = world.reference_function(ModuleId::GLOBAL, "one", 0);

    let answer = last_answer(&answers, one);
    assert_eq!((answer.kind.as_str(), answer.why.as_str()), ("value", ""));
    assert!(!answer.withheld, "a settled walk publishes its return");
}

/// `spin/1` only calls itself, so it has no value and `g/1`, which calls it
/// first, can never reach `h/0`. No single walk can tell a loop from a callee
/// that never learned its answer, so the walks of `g/1` and of its caller claim
/// no more than that the callee had no value.
#[test]
fn a_caller_of_an_endless_loop_publishes_that_its_callee_had_no_value() {
    let (mut world, answers) = walk_answers(
        "def spin(x), do: spin(x)\ndef h(), do: :reached\ndef g(x) do\n  spin(x)\n  h()\nend\ndef main(), do: g(0)\n",
    );
    let g = world.reference_function(ModuleId::GLOBAL, "g", 1);
    let main = world.reference_function(ModuleId::GLOBAL, "main", 0);

    for caller in [g, main] {
        let answer = last_answer(&answers, caller);
        assert_eq!((answer.kind.as_str(), answer.why.as_str()), ("unknown", "partner_read"));
    }
}

/// A function that calls itself reads its own return while it is still
/// climbing, and has no value to read: the walk says it is unknown, not that it
/// never returns, because the climb has not concluded.
#[test]
fn a_function_that_reads_its_own_unanswered_return_publishes_unknown_partner_read() {
    let (mut world, answers) = walk_answers("def spin(x), do: spin(x)\ndef main(), do: spin(0)\n");
    let spin = world.reference_function(ModuleId::GLOBAL, "spin", 1);

    let answer = last_answer(&answers, spin);
    assert_eq!((answer.kind.as_str(), answer.why.as_str()), ("unknown", "partner_read"));
}

/// `choose/1` has a value for 0 and hands everything else to a callee without
/// one. What it publishes is the value so far, and why it may not be all.
#[test]
fn a_function_with_one_open_path_publishes_its_value_and_the_reason() {
    let (mut world, answers) = walk_answers(concat!(
        "def spin(x), do: spin(x)\n",
        "def choose(0), do: :ok\n",
        "def choose(x), do: spin(x)\n",
        "def main(), do: choose(length([1, 2]))\n",
    ));
    let choose = world.reference_function(ModuleId::GLOBAL, "choose", 1);

    let answer = last_answer(&answers, choose);
    assert_eq!(
        (answer.kind.as_str(), answer.why.as_str()),
        ("value_so_far", "partner_read")
    );
    assert!(!answer.withheld, "a value so far is a return its readers can use");
}

/// The arguments past an extern's declared parameters are part of its domain
/// too. A float takes no variadic position, so a call that sends one raises
/// whenever it is made.
#[test]
fn an_extern_sent_a_value_no_variadic_position_takes_never_returns() {
    let run = run_walk(
        "extern \"C\" defp libc::printf(c_string, ...) :: c_int\ndef main() do libc::printf(\"%f\", 1.5) end\n",
    );

    assert!(!run.resolved, "the refused call leaves the program unsettled");
    assert_eq!(
        run.answers
            .iter()
            .filter(|answer| answer.kind == "never_returns" && answer.why == "contract_rejects")
            .count(),
        1,
        "the extern's one activation says that its contract is the proof: {:#?}",
        run.answers
    );
}

/// An extern call whose argument fits the declared domain only in part can
/// return: some of the values it may be sent are ones the extern takes. The
/// caller reads the declared result, never "does not return", so the walk goes
/// on past the call. `Enum.at/2` is a loop, so the caller answers so far, and the
/// loop ends.
#[test]
fn a_call_of_an_extern_that_takes_part_of_the_argument_answers_the_declared_result() {
    let mut run =
        run_walk("extern \"C\" defp libc::abs(c_int) :: c_int\ndef main(), do: libc::abs(Enum.at([5, :a], 0))\n");
    let main = run.world.reference_function(ModuleId::GLOBAL, "main", 0);

    let answer = last_answer(&run.answers, main);
    assert_eq!(
        (answer.kind.as_str(), answer.why.as_str()),
        ("value_so_far", "partner_read")
    );
    let main = run.world.activation_key(run.root, main, &[]);
    let int = run.world.types_mut().int();
    assert_eq!(concluded_value(&mut run.world, &main), int);
}

/// An extern takes nothing outside its declared domain, so a call whose
/// argument lies wholly outside it raises whenever it is made: it never
/// returns, and the walk of the extern says that its contract is the proof. Its
/// caller never returns because the extern does not.
#[test]
fn an_extern_whose_contract_takes_none_of_the_argument_never_returns_because_the_contract_rejects_it() {
    let mut run = run_walk("extern \"C\" defp libc::abs(c_int) :: c_int\ndef main(), do: libc::abs(:a)\n");
    let abs = run.world.reference_function(ModuleId::GLOBAL, "libc::abs", 1);

    let answer = last_answer(&run.answers, abs);
    assert_eq!(
        (answer.kind.as_str(), answer.why.as_str()),
        ("never_returns", "contract_rejects")
    );
    let main = run.world.reference_function(ModuleId::GLOBAL, "main", 0);
    let answer = last_answer(&run.answers, main);
    assert_eq!(
        (answer.kind.as_str(), answer.why.as_str()),
        ("never_returns", "callee_never_returns")
    );
}

fn ty_union(world: &mut World, a: Ty, b: Ty) -> Ty {
    world.types_mut().union(a, b)
}

/// Two values join by union. What a value joins with says whether it is all
/// there is: beside a path that provably does not return it still is, beside
/// one nobody knows the answer of it is only the value so far.
#[test]
fn a_value_joined_with_an_open_path_is_only_the_value_so_far() {
    let mut world = World::new();
    let a = world.types_mut().atom_lit("a");
    let b = world.types_mut().atom_lit("b");
    let union = ty_union(&mut world, a, b);
    let open = |ty, why| PathResult::ValueSoFar(ty, why);
    let (read, awaited) = (UnknownWhy::PartnerRead, UnknownWhy::Awaited);
    let joins = [
        (PathResult::Value(a), PathResult::Value(b), PathResult::Value(union)),
        (PathResult::Value(a), PathResult::Value(a), PathResult::Value(a)),
        (PathResult::Value(a), PathResult::NO_PATH, PathResult::Value(a)),
        (PathResult::Value(a), PathResult::Unknown(read), open(a, read)),
        (PathResult::Value(b), open(a, read), open(union, read)),
        (PathResult::Unknown(awaited), open(a, read), open(a, awaited)),
        (PathResult::NO_PATH, open(a, read), open(a, read)),
    ];

    for (left, right, joined) in joins {
        assert_eq!(join_path_results(world.types_mut(), left, right), joined);
        assert_eq!(join_path_results(world.types_mut(), right, left), joined);
    }
}

/// A join stands for both of its paths. It is a proof that nothing returns only
/// when both are. A path that still waits keeps the whole waiting, because the
/// wait ends with the run made again. A path that is open only because its
/// callee is gives way to one with a reason of its own, so what is left open for
/// its callees waits on nothing else. Of two reasons of their own the same one is
/// kept every time. Which side a path is on does not matter.
#[test]
fn joined_paths_are_open_for_the_reason_that_has_to_be_seen() {
    let mut world = World::new();
    let (one, two) = (world.types_mut().atom_lit("one"), world.types_mut().atom_lit("two"));
    let both = world.types_mut().union(one, two);
    let never = PathResult::NeverReturns(NoReturnWhy::CalleeNeverReturns);
    let own = UnknownWhy::ClauseInputShort;
    for (a, b, joined) in [
        (never, PathResult::NO_PATH, never),
        (never, PathResult::Unknown(own), PathResult::Unknown(own)),
        (never, PathResult::Value(one), PathResult::Value(one)),
        (PathResult::Value(one), PathResult::Value(two), PathResult::Value(both)),
        (
            PathResult::Value(one),
            PathResult::Unknown(own),
            PathResult::ValueSoFar(one, own),
        ),
        (
            PathResult::Value(one),
            PathResult::ValueSoFar(two, own),
            PathResult::ValueSoFar(both, own),
        ),
        (
            PathResult::Unknown(UnknownWhy::PartnerRead),
            PathResult::Unknown(own),
            PathResult::Unknown(own),
        ),
        (
            PathResult::Unknown(UnknownWhy::Awaited),
            PathResult::Unknown(own),
            PathResult::Unknown(UnknownWhy::Awaited),
        ),
        (
            PathResult::ValueSoFar(one, UnknownWhy::PartnerRead),
            PathResult::ValueSoFar(two, UnknownWhy::Awaited),
            PathResult::ValueSoFar(both, UnknownWhy::Awaited),
        ),
        (
            PathResult::Unknown(own),
            PathResult::Unknown(UnknownWhy::CalleeTypeOpen),
            PathResult::Unknown(UnknownWhy::CalleeTypeOpen),
        ),
        (
            PathResult::ValueSoFar(one, own),
            PathResult::ValueSoFar(two, UnknownWhy::CalleeTypeOpen),
            PathResult::ValueSoFar(both, UnknownWhy::CalleeTypeOpen),
        ),
    ] {
        assert_eq!(join_path_results(world.types_mut(), a, b), joined, "{a:?} beside {b:?}");
        assert_eq!(join_path_results(world.types_mut(), b, a), joined, "{b:?} beside {a:?}");
    }
}

/// `Sz.size` over two impls whose bodies fault on every value of their own
/// type, so what a call of it does is decided by what it is sent. The wide
/// receiver is `integer | atom`, known to the compiler only as the union.
const FAULTING_IMPLS: &str = r#"
defprotocol Sz do
  def size(value)
end

defimpl Sz, for: Integer do
  def size(i), do: map_size(i)
end

defimpl Sz, for: Atom do
  def size(a), do: map_size(a)
end
"#;

/// `Sz.size` over two impls that answer, called once with a known integer
/// and once with a value that is an integer or an atom.
const ANSWERING_IMPLS: &str = r#"
defprotocol Sz do
  def size(value)
end

defimpl Sz, for: Integer do
  def size(i), do: i
end

defimpl Sz, for: Atom do
  def size(_), do: 0
end

def main(), do: {Sz.size(1), Sz.size(Enum.at([1, :a], 0))}
"#;

/// The `narrowed` bit of every target of every published call named `callee`
/// whose receiver is `receiver`, as the public trace shows them.
fn narrowed_bits(source: &str, callee: &str, receiver: &str) -> Vec<bool> {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(source);
    trace
        .events_named(&["fz", "compiler2", "callsite", "defined"])
        .iter()
        .filter_map(|event| event.semantic["targets"].as_array())
        .flatten()
        .filter(|target| target["callee"]["name"] == callee && target["inputs"][0] == receiver)
        .map(|target| {
            target["narrowed"]
                .as_bool()
                .expect("a target says whether it was narrowed")
        })
        .collect()
}

/// A protocol call whose receiver is wider than an impl's type reaches that
/// impl only if the value turns out to be of its kind: the impl was chosen
/// by narrowing the argument.
#[test]
fn an_impl_chosen_by_narrowing_a_wider_receiver_is_marked_narrowed() {
    let bits = narrowed_bits(ANSWERING_IMPLS, "size", "int");
    assert!(
        bits.contains(&true),
        "`int` is narrower than the `int | atom` the second call sends: {bits:?}"
    );
}

/// A target whose input is exactly what was sent was not chosen by narrowing
/// anything.
#[test]
fn a_target_whose_input_is_what_was_sent_is_not_narrowed() {
    let bits = narrowed_bits(ANSWERING_IMPLS, "size", "int");
    assert!(
        bits.contains(&false),
        "`Sz.size(1)` sends `int` to the impl for `int`: {bits:?}"
    );
}

/// Two observations of one target say it was narrowed only if each did: one
/// observation that sent exactly the target's input keeps it a real edge.
#[test]
fn two_observations_of_a_target_are_narrowed_only_when_both_are() {
    let mut world = World::new();
    let int = world.types_mut().int();
    let callee = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "impl", 1);
    let target = |narrowed| CallTargetSummary {
        selector: None,
        narrowed,
        callee: SelectedCallee::Function(callee),
        surface_inputs: vec![int],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: PathResult::Unknown(UnknownWhy::PartnerRead),
    };
    for (first, second, merged) in [
        (true, true, true),
        (true, false, false),
        (false, true, false),
        (false, false, false),
    ] {
        let mut current = vec![target(first)];
        merge_call_targets(&mut world, &mut current, vec![target(second)]).expect("targets merge");
        assert_eq!(current.len(), 1, "one target observed twice stays one target");
        assert_eq!(current[0].narrowed, merged, "first {first}, second {second}");
    }
}

/// Every impl faults on its own kind, and the receiver is only known to be
/// one kind or the other: the call faults whichever way the value turns out,
/// but each impl is reached only if the value is of its kind, so no impl is
/// proof by itself. The program compiles, and the fault is the run's to
/// raise.
#[test]
fn a_call_whose_only_faulting_targets_were_chosen_by_narrowing_is_not_doomed() {
    let source = format!("{FAULTING_IMPLS}\ndef main(), do: Sz.size(Enum.at([1, :a], 0))\n");
    let trace = crate::telemetry::public_trace::PublicTrace::compile(&source);
    assert!(
        matches!(trace.outcome, DriveOutcome::Resolved),
        "narrowed targets that fault do not refuse the program"
    );
}

/// The same impls called with a value known to be an integer: the one target
/// takes exactly what was sent, so its fault is a fault of the call.
#[test]
fn a_call_whose_faulting_target_takes_exactly_what_was_sent_is_still_doomed() {
    let source = format!("{FAULTING_IMPLS}\ndef main(), do: Sz.size(1)\n");
    let trace = crate::telemetry::public_trace::PublicTrace::compile(&source);
    assert!(
        matches!(trace.outcome, DriveOutcome::Fatal { .. }),
        "an un-narrowed faulting target dooms its call"
    );
}

/// A closure call sends its arguments to the closure's own activation, so the
/// closure takes exactly what was sent: only a protocol dispatch chooses a
/// target by narrowing.
#[test]
fn a_closure_takes_exactly_what_was_sent_so_it_is_never_narrowed() {
    let source = "def main() do\n  f = fn x -> x end\n  g = if System.argv() == [], do: f, else: fn y -> y end\n  g.(Enum.at([1, 2.5], 0))\nend\n";
    let trace = crate::telemetry::public_trace::PublicTrace::compile(source);
    let closure_targets: Vec<_> = trace
        .events_named(&["fz", "compiler2", "callsite", "defined"])
        .iter()
        .filter_map(|event| event.semantic["targets"].as_array())
        .flatten()
        .filter(|target| {
            target["callee"]["name"]
                .as_str()
                .is_some_and(|name| name.contains("#lambda"))
        })
        .collect();
    assert!(!closure_targets.is_empty(), "the program calls a closure");
    assert!(
        closure_targets.iter().all(|target| target["narrowed"] == false),
        "{closure_targets:?}"
    );
}

#[test]
fn a_literal_frame_keeps_its_saved_cell_and_ends_after_the_pop() {
    let mut world = World::new();
    let atom = |name: &str| LiteralTerm::from(GroundValue::Atom(name.to_owned()));
    let items = vec![atom("array"), atom("ok")];
    let summary = literal_term_ty(&mut world, &LiteralTerm::List(items.clone()));
    let frame = literal_prefix_ty(&mut world, &items, 2, summary);
    let t = world.types_mut();
    let nil = t.empty_list();
    let tag = t.atom_lit("array");
    let short = t.cons_cell(tag, nil);
    assert!(t.is_disjoint(&frame, &short), "the marked literal has a saved cell");
    let payload = t.list_tail_type(&frame);
    assert_eq!(t.list_head_type(&payload), t.atom_lit("ok"));
    assert_eq!(t.list_tail_type(&payload), nil);
}

#[test]
fn a_pattern_reading_two_cells_does_the_same_work_for_any_longer_literal() {
    fn refine(len: usize) -> (usize, usize) {
        let mut world = World::new();
        let atom = LiteralTerm::from(GroundValue::Atom("x".into()));
        let items = vec![atom; len];
        let x = world.types_mut().atom_lit("x");
        let summary = world.types_mut().non_empty_list(x);
        let before = world.types().interning_work_stats();
        let input = literal_prefix_ty(&mut world, &items, 2, summary);
        let after = world.types().interning_work_stats();
        let types = world.types_mut();
        let second = types.list_tail_type(&input);
        let rest = types.list_tail_type(&second);
        assert_eq!(rest, summary, "the remaining literal cells are present");
        (
            after.inserted - before.inserted,
            after.raw_index_probes - before.raw_index_probes,
        )
    }
    assert_eq!(refine(3), refine(1024));
}

#[test]
fn a_dynamic_map_key_without_a_kind_keeps_the_plain_map_approximation() {
    let mut world = World::new();
    let key = ValueId::from_u32(0);
    let value = ValueId::from_u32(1);
    let mut values = ProjectedScope::default();
    values.insert(key, world.types_mut().none());
    let int = world.types_mut().int();
    values.insert(value, int);
    let entries = [(
        LoweredMapKey {
            value: key,
            literal: None,
        },
        value,
    )];

    assert_eq!(map_ty(&mut world, &values, &entries), Some(world.types().plain_map()));
}

#[test]
fn the_thousand_call_sum_waits_for_the_return_of_f_without_a_pass_for_its_body() {
    crate::compiler2::drive_harness::on_compiler_stack(|| {
        let drive = crate::compiler2::drive_harness::Drive::fixture(1253).program_entry();
        let starts = JobStarts::install(drive.telemetry());
        let settled = drive.dump_stage(DumpStage::Backend);
        let main = settled.functions().id_in_module("Main", "main", 0);
        let demand_runs = starts
            .0
            .borrow()
            .iter()
            .filter(|job| matches!(job, Job::DeriveRuntimeDemand(key) if key.activation.function == main))
            .count();
        assert_eq!(
            demand_runs, 4,
            "demand travels from inspect through addition to f before main concludes"
        );
        assert_eq!(
            starts.count_function(main),
            4,
            "main can send f its inputs before f has been lowered"
        );
    });
}

#[test]
fn list_arguments_wait_only_for_the_dispatch_plan_in_the_selected_clause() {
    let settled = crate::compiler2::drive_harness::Drive::source(
        "selected_list.fz",
        "def used([head | _]), do: head
         def unused([head | _]), do: head
         def pick(x) when is_integer(x), do: used([1, 2])
         def pick(x) when is_float(x), do: unused([2, 3])
         def main(), do: pick(1)",
    )
    .settle();
    let pick = settled.functions().id("pick", 1);
    let used = settled.functions().id("used", 1);
    let plans: Vec<_> = settled
        .outputs()
        .stops_matching(|job| matches!(job, Job::AnalyzeActivation(key) if key.function == pick))
        .into_iter()
        .filter_map(|stop| stop.effects)
        .flat_map(|effects| effects.waits)
        .filter_map(|wait| match wait.fact() {
            FactKey::EntryDispatch(function) => Some(*function),
            _ => None,
        })
        .collect();
    assert_eq!(plans, [used], "an integer cannot reach the float clause");
}

/// Control never enters a handler whose `try` cannot raise, so nothing arrives
/// at its parameters: the analysis types them `none`, the empty set, rather
/// than leaving them with no type for each reader to invent one. An entry the
/// walk reaches keeps the types the walk gave it.
#[test]
fn the_inputs_of_an_entry_nothing_reaches_are_none() {
    let tel = ConfiguredTelemetry::new();
    let starts = JobStarts::install(&tel);
    let mut world = World::new();
    world.submit_code(
        Some("unreached_handler.fz".to_string()),
        "def main() do\n  try do\n    42\n  rescue\n    e -> e\n  end\nend\n".to_string(),
    );
    world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let none = world.types_mut().none();
    let function = world.reference_function(ModuleId::GLOBAL, "main", 0);
    let activation = starts
        .activations(function)
        .into_iter()
        .next()
        .expect("main/0 is analysed");
    let analysis = world
        .activation_analysis(&activation)
        .expect("main/0 has a settled analysis");
    let lowered = world.lowered_body(function);
    let LoweredBody::Clauses { clauses, entries, .. } = &*lowered;
    let reached = analysis.reached_entries(clauses);
    let handler_inputs = entries
        .iter()
        .enumerate()
        .filter(|(index, entry)| {
            entry.origin == crate::compiler2::body::ControlEntryOrigin::Handler
                && !reached.contains(&crate::compiler2::body::ControlEntryId::from_u32(*index as u32))
        })
        .flat_map(|(_, entry)| entry.params.iter().copied())
        .map(|param| analysis.value_types.get(&param).copied())
        .collect::<Vec<_>>();
    assert!(
        !handler_inputs.is_empty(),
        "the rescue is a handler entry the walk never reaches"
    );
    assert!(
        handler_inputs.iter().all(|ty| *ty == Some(none)),
        "every parameter of the unreached handler is none, not missing: {handler_inputs:?}"
    );
}

/// Track the walk itself, including calls whose target is still unknown.
/// Losing a site even briefly and finding it again would fool a final count.
#[test]
fn successive_walks_keep_every_site_they_reached_on_these_programs() {
    for (fixture, expected) in [
        ("fixtures/00567_fz_f98_range_map_converges.fz", 60),
        ("fixtures/00571_enum_predicate_search.fz", 243),
        ("fixtures/00420_enum_take_drop_split.fz", 363),
    ] {
        let tel = ConfiguredTelemetry::new();
        let reached = Rc::new(RefCell::new(HashMap::<ActivationKey, HashSet<CallSiteId>>::default()));
        let observations = Rc::clone(&reached);
        tel.attach_raw_event2::<ActivationKey, Vec<CallEmission>, _>(
            &["fz", "compiler2", "semantic", "reached_calls"],
            move |_, _, _, activation, calls| {
                let current = calls.iter().map(|call| call.key.callsite).collect::<HashSet<_>>();
                let mut observations = observations.borrow_mut();
                let previous = observations.entry(activation.clone()).or_default();
                assert!(
                    previous.is_subset(&current),
                    "{fixture}: {activation:?} stopped reaching {:?}",
                    previous.difference(&current).collect::<Vec<_>>()
                );
                *previous = current;
            },
        );
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some(fixture.into()),
            text: std::fs::read_to_string(fixture).unwrap(),
        });
        compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        assert!(matches!(compiler.drive(), DriveOutcome::Resolved), "{fixture}");
        assert_eq!(
            reached.borrow().values().map(HashSet::len).sum::<usize>(),
            expected,
            "{fixture}"
        );
    }
}

/// A function's return is the union of what its clauses give, and each clause's
/// own answer stands beside it. `val(n)` over a value of any type answers `int`
/// from its guarded clause and `[7]` from the other, though its union is both.
#[test]
fn each_reachable_clause_answers_its_own_return_beside_the_union() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("clause_returns.fz".to_string()),
        "def val(n) when is_integer(n) and n > 0, do: n\n\
         def val(_), do: [7]\n\
         def main() do\n  send(self(), 5)\n  n = receive do\n    term -> term\n  end\n  val(n)\nend\n"
            .to_string(),
    );
    world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let starts = JobStarts::install(&tel);
    assert!(matches!(
        ExecutionContext::new(&mut world, &tel).drive(),
        DriveOutcome::Resolved
    ));
    let val = world.reference_function(ModuleId::GLOBAL, "val", 1);
    let activations = starts.activations(val);
    assert_eq!(activations.len(), 1, "val/1 is called with one row");
    let activation = activations.into_iter().next().expect("one activation");
    let int = world.types_mut().int();
    let list = world.types_mut().non_empty_list(int);
    let answered = world.clause_returns(&activation);
    let shown = |world: &World, answers: &[(u32, PathResult)]| {
        answers
            .iter()
            .map(|(body, answer)| match answer.value_so_far() {
                Some(ty) => format!("{body}: {}", world.types().display(&ty)),
                None => format!("{body}: {answer:?}"),
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        answered.iter().map(|(body, _)| *body).collect::<Vec<_>>(),
        [0, 1],
        "both clauses are reachable: {:?}",
        shown(&world, &answered)
    );
    let value = |answer: PathResult| answer.value_so_far().expect("a clause that answers");
    assert!(
        world.types().is_equivalent(&value(answered[0].1), &int),
        "the guarded clause gives the int it was handed: {:?}",
        shown(&world, &answered)
    );
    assert!(
        world.types().is_subtype(&value(answered[1].1), &list),
        "the other clause gives only its list: {:?}",
        shown(&world, &answered)
    );
}
