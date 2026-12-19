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

mod walk_depth {
    use crate::compiler2::drive::FactKey;
    use crate::compiler2::drive_harness::{entries_walked, on_a_small_stack, settle_only};
    use crate::compiler2::{ExecutableNeed, World};
    use crate::telemetry::{Capture, ConfiguredTelemetry};

    /// Derives the executable facts of `f`, whose body is `steps` then `x`, on
    /// a small stack, demanding nothing but that one fact; `f` is the root, so
    /// its executable is the root's. Answers the most entries one needs walk
    /// of it visited.
    fn deepest_needs_walk(steps: String) -> u64 {
        on_a_small_stack(move || {
            let tel = ConfiguredTelemetry::new();
            let walks = Capture::new();
            walks.install(&tel, &["fz", "compiler2", "executable_facts", "walk"]);
            let mut world = World::new();
            world.submit_code(
                Some("long_body.fz".to_string()),
                format!("def f(x) do\n{steps}    x\nend\n"),
            );
            let root = world.submit_root(None, "f".to_string(), 1, ExecutableNeed::Value);
            let fact = FactKey::ExecutableFacts(world.root_entry_executable(root));
            settle_only(&mut world, &tel, &fact);
            entries_walked(&walks).into_iter().max().expect("f's needs are walked")
        })
    }

    /// What a call is asked to return is what the entry it delivers to needs
    /// of its value, so the walk reaches the end of a chain of ten thousand
    /// calls before it can answer the first; it holds that chain on the heap.
    #[test]
    fn a_chain_of_ten_thousand_calls_walks_its_needs_on_a_small_stack() {
        let steps = (1..=10_000).map(|i| format!("    x = x + {i}\n")).collect::<String>();
        assert_eq!(
            deepest_needs_walk(steps),
            10_000,
            "one entry per call, each walked once"
        );
    }

    /// Both arms of each `if` deliver to the join that continues the body, so
    /// the walk reaches the rest of the body through every earlier `if`; the
    /// join, reached again with the need it was walked with, answers from the
    /// walk table.
    #[test]
    fn a_chain_of_two_thousand_ifs_walks_its_needs_on_a_small_stack() {
        let steps = (1..=2_000)
            .map(|i| format!("    x = if x > {i}, do: x + 1, else: x + 2\n"))
            .collect::<String>();
        assert!(
            deepest_needs_walk(steps) >= 2_000 * 3,
            "each if walks its own entry and both arms"
        );
    }
}
