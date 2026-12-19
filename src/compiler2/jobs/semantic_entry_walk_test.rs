use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::telemetry::{Capture, ConfiguredTelemetry, Value};
use fz_engine::DriveOutcome;

/// The stack the walk runs on: the size Rust gives a spawned thread.
const WALK_STACK: usize = 2 << 20;

/// Drives `def f(x)` with `steps` as its body to settled facts, on a thread
/// with [`WALK_STACK`], and returns the most entries one semantic walk
/// visited. Driving settles every activation's analysis and lowers nothing.
fn deepest_walk(steps: String) -> u64 {
    std::thread::Builder::new()
        .stack_size(WALK_STACK)
        .spawn(move || {
            let tel = ConfiguredTelemetry::new();
            let walks = Capture::new();
            walks.install(&tel, &["fz", "compiler2", "semantic", "walk"]);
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
            walks
                .events()
                .iter()
                .map(|event| match event.measurements.get("entries_walked") {
                    Some(Value::U64(walked)) => *walked,
                    other => panic!("the walk reports entries_walked, found {other:?}"),
                })
                .max()
                .expect("the program has semantic walks")
        })
        .expect("spawn the walk's thread")
        .join()
        .expect("the walk finishes on its thread's stack")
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
