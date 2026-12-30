use super::{Arrivals, SemanticValues, ValueId, WaysIn, World, any_ty};
use crate::compiler2::drive_harness::{capture_semantic_walks, entries_walked, on_a_small_stack};
use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::telemetry::{Capture, ConfiguredTelemetry};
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
/// earlier `if`. The join, entered again with the scope it was walked with,
/// answers from the walk table.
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
    assert_eq!(Arrivals::from_paths(2).delivered(edge), Arrivals::Shared);
    assert_eq!(Arrivals::from_paths(1).delivered(edge), Arrivals::Once);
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
    assert_eq!(Arrivals::Once.delivered(join).delivered(next), Arrivals::Shared);
}

#[test]
fn an_awaited_result_stays_unknown_and_literals_belong_to_the_entry_that_wrote_them() {
    let mut world = World::new();
    let literal = ValueId::from_u32(1);
    let input = ValueId::from_u32(2);
    let mut values = SemanticValues::default();
    let placeholder = any_ty(&mut world);
    values.insert(literal, placeholder);
    values.int_constants.insert(literal, 3);
    values.bind_delivery(input, placeholder, true);
    assert!(values.is_unknown(input));
    assert!(values.get(&literal).is_some());
    assert!(!values.int_constants.contains_key(&literal));
}
