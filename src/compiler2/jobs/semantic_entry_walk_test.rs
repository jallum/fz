use super::{EntryScope, Held, ProjectedScope, ValueId, WaysIn, World};
use crate::compiler2::drive_harness::{
    FunctionCapture, capture_semantic_walks, entries_walked, function_id, on_a_small_stack,
};
use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::telemetry::{Capture, ConfiguredTelemetry, Value};
use fz_engine::DriveOutcome;

/// Drives `def f(x)` with `steps` as its body to settled facts on a small
/// stack, and returns the most entries one semantic walk visited. Driving
/// settles every activation's analysis and lowers nothing further.
fn deepest_walk(steps: String) -> u64 {
    on_a_small_stack(move || {
        let tel = ConfiguredTelemetry::new();
        let walks = Capture::new();
        capture_semantic_walks(&tel, &walks);
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("long_body.fz".to_string()),
            text: format!("def f(x) do\n{steps}    x\nend\ndef main(), do: IO.inspect(f(0))\n"),
        });
        compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        assert!(
            matches!(compiler.drive(), DriveOutcome::Resolved),
            "the program settles"
        );
        entries_walked(&walks)
            .into_iter()
            .max()
            .expect("the program has semantic walks")
    })
}

/// Each call's return enters the entry that continues the body, so a body of
/// ten thousand calls is a chain of ten thousand entries, walked at the depth
/// of one.
#[test]
fn a_chain_of_ten_thousand_calls_walks_on_a_small_stack() {
    let steps = (1..=10_000).map(|i| format!("    x = x + {i}\n")).collect::<String>();
    assert_eq!(deepest_walk(steps), 10_000, "one entry per call, each walked once");
}

/// Each `if` enters its arms, and both arms enter the join that continues the
/// body, so every later statement is reached inside the arms of every
/// earlier `if`. Equal scopes reaching the join share one visit.
#[test]
fn a_chain_of_two_thousand_ifs_walks_on_a_small_stack() {
    let steps = (1..=2_000)
        .map(|i| format!("    x = if x > {i}, do: x + 1, else: x + 2\n"))
        .collect::<String>();
    assert!(
        deepest_walk(steps) >= 2_000 * 3,
        "each if walks its own entry and both arms"
    );
}

#[test]
fn a_single_edge_can_still_deliver_two_input_rows() {
    let edge = WaysIn {
        deliveries: 1,
        branches: 0,
    };
    assert!(!EntryScope::start(2, 1, Default::default()).transfers(edge));
    assert!(EntryScope::start(1, 1, Default::default()).transfers(edge));
}

#[test]
fn a_join_ends_exclusive_delivery_even_after_the_arms_converge() {
    let join = WaysIn {
        deliveries: 2,
        branches: 0,
    };
    let next = WaysIn {
        deliveries: 1,
        branches: 0,
    };
    let start = EntryScope::start(1, 1, Default::default());
    assert!(!start.transfers(join));
    let shared = EntryScope::Projected(start.empty_scope());
    assert!(!shared.transfers(next));
}

#[test]
fn an_awaited_result_stays_unknown_and_literals_belong_to_the_entry_that_wrote_them() {
    let mut world = World::new();
    let literal = ValueId::from_u32(1);
    let input = ValueId::from_u32(2);
    let mut values = EntryScope::start(1, 3, Default::default());
    let three = world.types_mut().int_lit(3);
    values.insert(literal, three);
    values.int_constants.insert(literal, 3);
    values.bind_delivery(input, Held::Unknown);
    assert!(values.is_unknown(input));
    assert!(values.get(&literal).is_some());
    assert!(!values.int_constants.contains_key(&literal));
}

/// One semantic walk of a function: the kind and the reason of its answer,
/// whether it withheld that answer, and how many entries it visited.
#[derive(Debug)]
struct WalkSeen {
    kind: String,
    why: String,
    withheld: bool,
    entries: u64,
    bindings: u64,
}

/// Every semantic walk of `name/arity`, in order, while `text` is driven to
/// settled facts from `main/0`.
fn walks_of(text: &str, name: &str, arity: u64) -> Vec<WalkSeen> {
    let tel = ConfiguredTelemetry::new();
    let walks = Capture::new();
    capture_semantic_walks(&tel, &walks);
    let functions = FunctionCapture::new();
    functions.install(&tel);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("walks_of.fz".to_string()),
        text: text.to_string(),
    });
    compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert!(
        matches!(compiler.drive(), DriveOutcome::Resolved),
        "the program settles"
    );
    let walked = u64::from(function_id(&functions, name, arity).as_u32());
    let text_of = |value: Option<&Value<'_>>| match value {
        Some(Value::Str(text)) => text.to_string(),
        other => panic!("a walk names its answer: {other:?}"),
    };
    walks
        .events()
        .iter()
        .filter(|event| matches!(event.metadata.get("function_id"), Some(Value::U64(id)) if *id == walked))
        .map(|event| WalkSeen {
            kind: text_of(event.metadata.get("return_kind")),
            why: text_of(event.metadata.get("return_why")),
            withheld: matches!(event.metadata.get("return_withheld"), Some(Value::Bool(true))),
            bindings: match event.measurements.get("scope_bindings") {
                Some(Value::U64(n)) => *n,
                other => panic!("a walk counts its scope bindings {other:?}"),
            },
            entries: match event.measurements.get("entries_walked") {
                Some(Value::U64(entries)) => *entries,
                other => panic!("a walk counts its entries: {other:?}"),
            },
        })
        .collect()
}

/// A pin compares the subject with the pinned value itself. While the call
/// that binds `m` is still awaited, nobody knows that value, so the walk
/// cannot say which branch the match takes: it answers that it is waiting,
/// and never a value worked out from a stand-in for `m`.
#[test]
fn a_match_on_a_pin_bound_to_an_awaited_call_waits_for_it() {
    let walks = walks_of(
        "def g(n), do: n + 1\n\
         def f(x) do\n  m = g(x)\n  case x do\n    ^m -> :same\n    _ -> :other\n  end\nend\n\
         def main(), do: IO.inspect(f(0))\n",
        "f",
        1,
    );
    assert!(
        walks.iter().any(|walk| walk.kind == "unknown" && walk.why == "awaited"),
        "some walk of f reaches the match before g has answered: {walks:?}"
    );
    assert!(
        !walks.iter().any(|walk| walk.kind == "value" && walk.withheld),
        "no walk of f works out a value while it waits: {walks:?}"
    );
}

/// A call that is handed a value nobody knows yet waits, and the walk goes
/// on past it, so a call further down the body that does not read that value
/// is still reached. The first walk of `main` therefore visits every entry
/// the last one does, however many of its calls it waits for.
#[test]
fn a_walk_goes_on_past_a_call_handed_an_awaited_value() {
    let walks = walks_of(
        "def g(n), do: n + 1\n\
         def main() do\n  a = g(1)\n  IO.inspect(a)\n  b = g(2)\n  IO.inspect(b)\n  c = g(3)\n  IO.inspect(c)\nend\n",
        "main",
        0,
    );
    let (first, last) = (
        walks.first().expect("main is walked"),
        walks.last().expect("main is walked"),
    );
    assert!(first.withheld, "the first walk of main waits for g: {walks:?}");
    assert_eq!(
        first.entries, last.entries,
        "the first walk already reaches every entry: {walks:?}"
    );
}

#[test]
fn a_unique_delivery_reads_types_and_unknown_marks_without_searching_earlier_bindings() {
    use crate::compiler2::body::value_id_comparisons;

    let mut world = World::new();
    let ty = world.types_mut().any();
    let mut values = EntryScope::start(1, 1024, Default::default());
    let before = value_id_comparisons();
    for i in 0..1024 {
        values.bind_delivery(
            ValueId::from_u32(i),
            if i % 2 == 0 { Held::Unknown } else { Held::Known(ty) },
        );
    }
    for i in (0..1024).rev() {
        let id = ValueId::from_u32(i);
        assert_eq!(values.get(&id), (i % 2 != 0).then_some(&ty));
        assert_eq!(values.is_unknown(id), i % 2 == 0);
    }
    assert_eq!(value_id_comparisons() - before, 0);
}

#[test]
fn a_projected_capture_remembers_what_the_caller_admitted_before_narrowing() {
    use super::MapReach;
    let mut world = World::new();
    let input = ValueId::from_u32(0);
    let original = world.types_mut().any();
    let narrowed = world.types_mut().int();
    let mut parent = EntryScope::start(1, 3, Default::default());
    parent.insert(input, original);
    let mut arm = parent.empty_scope();
    arm.inherit(&parent, input);
    arm.narrow(world.types(), input, narrowed);
    assert_eq!(arm.get(&input), Some(&narrowed));
    assert_ne!(
        MapReach::of(world.types(), &original),
        MapReach::of(world.types(), &narrowed)
    );
    let mut nested = arm.empty_scope();
    nested.inherit(&arm, input);
    assert_eq!(nested.get(&input), Some(&narrowed));
    assert_eq!(
        nested.entered(world.types(), input),
        MapReach::of(world.types(), &original)
    );

    let mut resume = arm.empty_scope();
    resume.bind_delivery(input, Held::Unknown);
    resume.inherit(&arm, input);
    assert!(
        resume.is_unknown(input),
        "a capture cannot overwrite a delivered binding"
    );
    assert_eq!(resume.entered(world.types(), input), MapReach::NONE);
}

#[test]
fn delivery_forgets_literals_but_keeps_narrowing_evidence() {
    use super::MapReach;
    let mut world = World::new();
    let id = ValueId::from_u32(0);
    let ty = world.types_mut().int();
    let any = world.types_mut().any();
    let entered = MapReach::of(world.types(), &any);
    let mut values = EntryScope::start(1, 3, Default::default());
    values.bind_input(world.types(), id, ty, entered);
    values.int_constants.insert(id, 7);
    values.bind_delivery(ValueId::from_u32(1), Held::Known(ty));
    assert!(values.int_constants.is_empty());
    assert_eq!(values.entered(world.types(), id), entered);
}

#[test]
fn the_order_of_inheriting_captures_does_not_change_the_incoming_scope() {
    let mut world = World::new();
    let ty = world.types_mut().int();
    let mut parent = EntryScope::start(1, 2, Default::default());
    let a = ValueId::from_u32(0);
    let b = ValueId::from_u32(1);
    parent.insert(a, ty);
    parent.insert_unknown(b);
    let mut left = ProjectedScope::default();
    left.inherit(&parent, a);
    left.inherit(&parent, b);
    let mut right = ProjectedScope::default();
    right.inherit(&parent, b);
    right.inherit(&parent, a);
    assert!(left == right);
    right.insert(b, ty);
    assert!(left != right);
}

#[test]
fn a_projected_binding_is_counted_once_when_its_scope_moves_into_the_arm() {
    let cost = |operand: &str| {
        let text =
            format!("def f(flag, x), do: if flag, do: {operand}, else: 2\ndef main(), do: f(System.argv() == [], 1)\n");
        let walks = walks_of(&text, "f", 2);
        let settled = walks.last().expect("f was analyzed");
        assert!(settled.entries >= 3, "both arms are reached {settled:?}");
        settled.bindings
    };
    assert_eq!(
        cost("x"),
        cost("1"),
        "the arm examines one binding whether captured or defined here"
    );
}
