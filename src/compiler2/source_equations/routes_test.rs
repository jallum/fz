use super::*;
use crate::compiler2::drive::Job;
use crate::compiler2::source_equations::family_inputs;

#[test]
fn route_cache_rechecks_a_changed_push_at_the_same_activation_links() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
    use crate::telemetry::ConfiguredTelemetry;

    const MAIN: &str = "def main(), do: EditRoute.walk(<<1, 0>>, :walk, [])\n";
    const PUSH_A: &str = r#"defmodule EditRoute do
  def walk(<<1, rest::binary>>, :walk, stack), do: check(rest, :scan, [:frame, :a | stack])
  def walk(<<0, rest::binary>>, :walk, stack), do: check(rest, :finish, [:done, :saved | stack])

  def check(rest, :scan, stack), do: walk(rest, :walk, stack)
  def check(rest, :pop, [:frame, _ | tail]), do: walk(rest, :walk, tail)
  def check(<<>>, :finish, [:done, :saved | tail]), do: finish(tail)

  def finish([:frame, :a | _]), do: 11
  def finish([:frame, :b | _]), do: 22
  def finish([]), do: 33
end
"#;
    let push = "check(rest, :scan, [:frame, :a | stack])";
    let push_b = PUSH_A.replace(push, "check(rest, :scan, [:frame, :b | stack])");
    let no_push = PUSH_A.replace(push, "check(rest, :scan, stack)");
    let run = |edits: &[&str], compare_routes: bool| {
        let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
        let submit = |compiler: &mut Compiler2<_>, name: &str, source: &str| {
            compiler.submit_code(CodeSubmission {
                name: Some(name.into()),
                text: source.into(),
            });
        };
        submit(&mut compiler, "route_main.fz", MAIN);
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        let mut observations = Vec::new();
        let mut snapshots = Vec::new();
        for edit in edits {
            submit(&mut compiler, "route_transfer.fz", edit);
            let result = compiler.run_root_interp(root).expect("execute current source");
            let world = compiler.world_mut();
            let tel = crate::telemetry::ConfiguredTelemetry::new();
            let targets = world.source_relations.seed_watches.keys().cloned().collect::<Vec<_>>();
            let mut snapshot = BTreeMap::new();
            let mut markers = BTreeSet::new();
            for target in targets {
                let mut uses = UseCollector::new(Job::AnalyzeActivation(target.clone()));
                let (_, family) = family_inputs(world, &tel, &target, &mut uses)
                    .expect("a finished compile leaves no stack proof waiting");
                let Some(family) = family else { continue };
                family.receiver_products(world, &tel, &target, &mut uses);
                let (reads, _) = uses.into_reads_waits();

                // Read the installed source proof again with the same world.
                // Retain its previously computed rows so pointer identity
                // proves a hit, rather than equality after a second solve.
                let proofs = family.seeds.iter().filter_map(|(_, _, proof)| proof.as_ref());
                let mut previous = Vec::new();
                for proof in proofs {
                    for (root, reach) in proof.routes.0.borrow().iter() {
                        if reach.rows.contains_key(&target) {
                            previous.push((proof, root.clone(), reach.rows.clone()));
                        }
                    }
                }
                let mut retry = UseCollector::new(Job::AnalyzeActivation(target.clone()));
                family.receiver_products(world, &tel, &target, &mut retry);

                for (proof, root, first_rows) in previous {
                    let roots = proof.routes.0.borrow();
                    let reach = &roots[&root];
                    assert!(
                        Rc::ptr_eq(&first_rows, &reach.rows),
                        "unchanged links reuse computed rows"
                    );
                    let rows = reach.rows[&target]
                        .iter()
                        .map(|row| row.stack)
                        .map(|stack| world.types().display(&stack))
                        .collect::<BTreeSet<_>>();
                    for stack in &rows {
                        if stack.contains(":a") {
                            markers.insert("a");
                        }
                        if stack.contains(":b") {
                            markers.insert("b");
                        }
                    }
                    for (caller, entry, _) in &reach.links {
                        let body = world.lowered_body(caller.function);
                        let LoweredBody::Clauses { entries, .. } = body.as_ref();
                        let LoweredTail::DirectCall { callsite, .. } = &entries[entry.as_u32() as usize].tail else {
                            panic!("a routed transfer starts at a direct call");
                        };
                        let targets = FactKey::CallSiteTargets(CallSiteKey {
                            activation: caller.clone(),
                            callsite: *callsite,
                        });
                        assert!(
                            reads.iter().any(|read| read.fact() == &targets),
                            "the receiver subscribes to each exact call target it used"
                        );
                    }
                    let producer = proof.native.as_ref().expect("solved stack route").clone();
                    snapshot.insert(
                        (root, target.clone()),
                        (reach.links.clone(), rows, reach.rows.clone(), producer),
                    );
                }
            }
            snapshots.push(snapshot);
            observations.push((result, markers));
        }
        if compare_routes {
            let first = &snapshots[0];
            let changed = &snapshots[1];
            assert!(
                first.iter().any(|(key, (links, before, earlier, earlier_producer))| {
                    changed
                        .get(key)
                        .is_some_and(|(later_links, after, later, later_producer)| {
                            links == later_links
                                && !Rc::ptr_eq(earlier, later)
                                && !Rc::ptr_eq(earlier_producer, later_producer)
                                && before.iter().any(|stack| stack.contains(":a"))
                                && after.iter().any(|stack| stack.contains(":b"))
                        })
                }),
                "a source edit replaces the materialization producer even when the dynamic route links stay identical"
            );
        }
        observations
    };
    let edits = [PUSH_A, push_b.as_str(), no_push.as_str(), PUSH_A];
    let expected = [
        (11, BTreeSet::from(["a"])),
        (22, BTreeSet::from(["b"])),
        (33, BTreeSet::new()),
        (11, BTreeSet::from(["a"])),
    ];
    let fresh = edits.iter().flat_map(|edit| run(&[*edit], false)).collect::<Vec<_>>();
    assert_eq!(fresh, expected, "fresh runtime and routed operands");
    assert_eq!(run(&edits, true), expected, "retained runtime and routed operands");
}
