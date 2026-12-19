use crate::compiler2::{ExecutableNeed, World};
use crate::telemetry::{Capture, ConfiguredTelemetry, Value};

/// Whether an entry is the continuation of one call is a fact of the body:
/// how many tails deliver to it. The needs walk reads that fact, so the
/// entries it reads to learn it grow with the body, not with the body times
/// its calls.
#[test]
fn each_further_call_in_a_body_adds_the_same_entries_read_for_deliveries() {
    let scanned = [20, 40, 60].map(entries_scanned_by_a_chain_of);
    assert_eq!(
        scanned[2] - scanned[1],
        scanned[1] - scanned[0],
        "twenty more calls add the same entries read wherever they come in the body: {scanned:?}"
    );
}

/// The entries the needs walks of `f` read to count deliveries, compiling a
/// body of `calls` sequential calls each of whose results the next one reads.
fn entries_scanned_by_a_chain_of(calls: usize) -> u64 {
    let steps = (1..=calls).map(|i| format!("    x = x + {i}\n")).collect::<String>();
    let source = format!("def f(x) do\n{steps}    x\nend\ndef main(), do: IO.inspect(f(0))\n");
    let tel = ConfiguredTelemetry::new();
    let walks = Capture::new();
    walks.install(&tel, &["fz", "compiler2", "executable_facts", "walk"]);
    let mut world = World::new();
    world.submit_code(Some("chain.fz".to_string()), source);
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let mut sessions = crate::compiler2::pull::ProductSessions::default();
    crate::compiler2::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
        .expect("the program should settle its backend product");
    let f = world
        .runtime_demand_facts()
        .map(|(key, _)| key.activation.function)
        .find(|function| world.function_surface(*function).name == "f")
        .expect("f has a runtime demand");
    walks
        .events()
        .iter()
        .filter(
            |event| matches!(event.metadata.get("function_id"), Some(Value::U64(id)) if *id == u64::from(f.as_u32())),
        )
        .map(|event| match event.measurements.get("entries_scanned") {
            Some(Value::U64(scanned)) => *scanned,
            other => panic!("the walk reports entries_scanned, found {other:?}"),
        })
        .sum()
}
