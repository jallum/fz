use crate::fast_hash::HashSet;
use fz_engine::SemanticOrd;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use super::super::drive::{FactKey, Job};
use super::super::drive_harness::Drive;
use super::super::world::JobCompletion;
use super::super::{CodeSubmission, Compiler2, ExecutableKey, ExecutableNeed, FunctionId, RootSubmission, World};
use super::{CallChain, ReachSeed, TransportOrigin};
use crate::telemetry::ConfiguredTelemetry;

/// The call-site targets of a settled executable, along `chain`, in semantic
/// order. Requires the executable's facts to be present.
fn executable_successors(world: &World, executable: &ExecutableKey, chain: CallChain) -> Vec<ExecutableKey> {
    let facts = world.executable_facts(executable).expect("settled executable facts");
    let mut successors = HashSet::default();
    for (callsite, summary) in facts.callsites() {
        if chain == CallChain::Direct
            && matches!(
                facts.callsite_return_origin(*callsite),
                Some(TransportOrigin::ClosureCallReturn { .. })
            )
        {
            continue;
        }
        let need = facts
            .callsite_needs()
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        for target in &summary.targets {
            if let Some(activation) = &target.activation {
                successors.insert(ExecutableKey {
                    activation: activation.clone(),
                    need,
                });
            }
        }
    }
    let mut successors = successors.into_iter().collect::<Vec<_>>();
    successors.sort_by(|left, right| left.semantic_cmp(right, world.types()));
    successors
}

/// The nodes reachable from `from` by at least one edge, found by walking
/// `executable_successors` directly. This is the question a reach fact
/// answers by walking the edge facts, so the plain walk is the oracle the
/// facts are checked against.
fn walked_reach(world: &World, from: &ExecutableKey, chain: CallChain) -> HashSet<ExecutableKey> {
    let mut reached = HashSet::default();
    let mut frontier = executable_successors(world, from, chain);
    while let Some(node) = frontier.pop() {
        if reached.insert(node.clone()) {
            frontier.extend(executable_successors(world, &node, chain));
        }
    }
    reached
}

fn static_reach(compiler: &Compiler2<ConfiguredTelemetry>, function: FunctionId) -> Rc<BTreeSet<FunctionId>> {
    Rc::clone(
        compiler
            .world()
            .static_reach(function)
            .unwrap_or_else(|| panic!("{function:?} should have a settled static reach")),
    )
}

fn is_recursive(compiler: &Compiler2<ConfiguredTelemetry>, function: FunctionId) -> bool {
    compiler
        .world()
        .body_keying(function)
        .unwrap_or_else(|| panic!("body keying for {function:?}"))
        .recursive
}

/// A function's static callees can grow after its reach settled: redefining
/// `b` so it calls `a` back closes a cycle through functions whose own
/// bodies did not change. Their reach must reopen and `Recursive` must turn
/// true, rather than keep the answer that was true before the new edge.
#[test]
fn a_callee_that_grows_an_edge_reopens_the_reach_above_it_and_closes_a_cycle() {
    let mut settled = Drive::fixture(611).settle();
    let a = settled.function("a", 2);
    let b = settled.function("b", 2);
    assert!(
        !is_recursive(settled.compiler(), a),
        "a chain that reaches no cycle is not recursive"
    );
    let before = static_reach(settled.compiler(), a);
    assert!(
        before.contains(&b) && !before.contains(&a),
        "a reaches b and nothing that leads back to a: {before:?}"
    );

    settled.compiler_mut().submit_code(CodeSubmission {
        name: Some("fixtures/00612_static_reach_edge_added_later_after.fz".to_string()),
        text: include_str!("../../fixtures/00612_static_reach_edge_added_later_after.fz").to_string(),
    });
    let outcome = settled.compiler_mut().drive();
    assert!(matches!(outcome, fz_engine::DriveOutcome::Resolved), "{outcome:?}");

    assert!(
        is_recursive(settled.compiler(), a) && is_recursive(settled.compiler(), b),
        "b now calls a, so each reaches itself through the other"
    );
    let after = static_reach(settled.compiler(), a);
    assert!(
        after.contains(&a) && after.contains(&b),
        "the reach above the changed callee was recomputed: {after:?}"
    );
    assert_eq!(
        after,
        static_reach(settled.compiler(), b),
        "mutually reachable functions share one reach"
    );
}

/// A closure created outside a recursion and threaded back through it leaves
/// the static call graph acyclic, so only the executable edges see the cycle.
/// Following every call target finds it; following direct calls alone does
/// not, since the way back runs through a closure call. Each settled reach is
/// also exactly what walking its successors finds.
#[test]
fn a_closure_threaded_through_a_recursion_is_a_cycle_only_when_closure_calls_are_followed() {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("fixtures/01434_closure_threaded_recursion.fz".to_string()),
        text: include_str!("../../fixtures/01434_closure_threaded_recursion.fz").to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler
        .drive_root_backend_work_starts(root)
        .expect("the fixture should settle its backend product");

    let reaches = compiler
        .world()
        .executable_reach_entries()
        .into_iter()
        .filter(|(executable, _)| match executable {
            ReachSeed::Entry(id) => *id == root,
            ReachSeed::Callee(key) => key.activation.root == root,
        })
        .collect::<Vec<_>>();
    for (seed, graph) in &reaches {
        let seed = seed.executable(compiler.world_mut());
        let mut nodes = walked_reach(compiler.world(), &seed, CallChain::All);
        nodes.insert(seed.clone());
        assert!(nodes.iter().all(|node| graph.nodes.contains(node)));
        for (chain, source) in [CallChain::Direct, CallChain::All]
            .into_iter()
            .flat_map(|chain| graph.nodes.iter().map(move |source| (chain, source)))
        {
            let expected = walked_reach(compiler.world(), source, chain);
            for target in &graph.nodes {
                assert_eq!(
                    graph.reaches(source, target, chain),
                    Some(source == target || expected.contains(target)),
                    "transport reach from {source:?} to {target:?} in {chain:?}"
                );
            }
        }
    }
    let world = compiler.world();
    let on_a_cycle = |wanted: CallChain| {
        reaches
            .iter()
            .flat_map(|(_, graph)| {
                graph.nodes.iter().filter(move |node| {
                    executable_successors(world, node, wanted)
                        .iter()
                        .any(|next| graph.reaches(next, node, wanted) == Some(true))
                })
            })
            .count()
    };
    assert_eq!(
        on_a_cycle(CallChain::Direct),
        0,
        "no chain of direct calls leads back to where it started"
    );
    assert!(
        on_a_cycle(CallChain::All) > 0,
        "the closure call carries the recursion back to its start"
    );
}

/// A reach fact owns its raw edges or subscribes to a settled descendant
/// whose closure owns them. A descendant that can return to the owner
/// cannot substitute a summary for its actual edges.
#[test]
fn a_reach_job_owns_each_reached_edge_directly_or_through_a_settled_descendant() {
    let settled = Drive::fixture(420).settle();
    let world = settled.world();
    let entries = world.static_reach_entries();
    assert!(!entries.is_empty());
    let mut shared = false;
    for (function, reach) in &entries {
        let mut raw = HashSet::default();
        let mut covered = HashSet::default();
        for usage in world.job_reads(&Job::DeriveStaticReach(*function)) {
            match *usage.fact() {
                FactKey::StaticCallees(node) => {
                    raw.insert(node);
                    covered.insert(node);
                }
                FactKey::StaticReach(node) => {
                    assert!(
                        matches!(usage, fz_engine::FactUse::Settled(_)),
                        "a reused closure must be settled"
                    );
                    assert!(node != *function && reach.contains(&node));
                    let descendants = world.static_reach(node).expect("a settled descendant closure");
                    assert!(!descendants.contains(function));
                    assert!(descendants.is_subset(reach));
                    covered.insert(node);
                    covered.extend(descendants.iter().copied());
                    shared = true;
                }
                FactKey::ExecutableReach(..) => panic!("static reach cannot read executable reach"),
                _ => (),
            }
        }
        assert!(raw.contains(function), "the owner reads its own direct edges");
        for node in reach.iter() {
            assert!(covered.contains(node), "the reach of {function:?} must cover {node:?}");
            if world
                .static_reach(*node)
                .is_some_and(|descendants| descendants.contains(function))
            {
                assert!(raw.contains(node), "a cycle member needs its own edge read");
            }
        }
    }
    assert!(shared, "the fixture should reuse at least one settled descendant");
}

/// The executable arms read the same way: the settled `ExecutableFacts` of
/// every executable the chain reaches, and no other reach.
#[test]
fn an_executable_reach_job_reads_the_facts_of_every_executable_it_reaches_and_no_other_reach() {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("fixtures/01434_closure_threaded_recursion.fz".to_string()),
        text: include_str!("../../fixtures/01434_closure_threaded_recursion.fz").to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler
        .drive_root_backend_work_starts(root)
        .expect("the fixture should settle its backend product");
    let world = compiler.world();
    let entries = world.executable_reach_entries();
    assert!(!entries.is_empty());
    for (executable, reach) in &entries {
        let reads = world
            .job_reads(&Job::DeriveExecutableReach(executable.clone()))
            .into_iter()
            .map(|usage| usage.fact().clone())
            .collect::<HashSet<_>>();
        for node in reach.nodes.iter() {
            assert!(
                reads.contains(&FactKey::ExecutableFacts(node.clone())),
                "the reach of {executable:?} must read the facts of {node:?}"
            );
        }
        assert!(
            reads
                .iter()
                .all(|fact| !matches!(fact, FactKey::StaticReach(_) | FactKey::ExecutableReach(..))),
            "the reach of {executable:?} reads another reach"
        );
    }
}

/// A static reach exists for each function whose recursion is asked, and no
/// reach is assembled for the functions only reached through those. Each
/// answer came with the recursion verdict it served.
#[test]
fn static_reach_on_enum_take_drop_split_covers_the_call_graph() {
    let settled = Drive::fixture(420).settle();
    let entries = settled.world().static_reach_entries();
    for (function, _) in &entries {
        assert!(
            settled.world().body_keying(*function).is_some(),
            "{function:?} has a static reach no recursion verdict asked for"
        );
    }
    let functions = entries.len();
    let edges: usize = entries
        .iter()
        .map(|(function, _)| settled.world().static_callees(*function).len())
        .sum();
    assert_eq!((functions, edges), (55, 98));
}

/// A reach job runs once to meet its cone and once more per callee whose
/// edges it had to wait for, so its runs are bounded by the size of the cone
/// it ends up holding.
#[test]
fn a_static_reach_job_runs_at_most_once_per_function_of_its_cone() {
    let drive = Drive::fixture(420);
    let runs = Rc::new(RefCell::new(Vec::<FunctionId>::new()));
    let observed = Rc::clone(&runs);
    drive.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _world, completion| {
            if let Job::DeriveStaticReach(function) = &completion.job {
                observed.borrow_mut().push(*function);
            }
        },
    );
    let settled = drive.settle();
    let runs = runs.borrow();
    for (function, reach) in settled.world().static_reach_entries() {
        let own = runs.iter().filter(|run| **run == function).count();
        assert!(
            own <= 1 + reach.len(),
            "{function:?} ran {own} times for a cone of {}",
            reach.len()
        );
    }
}

#[test]
fn removing_the_return_edge_of_a_diamond_opens_its_cycle_in_the_retained_compiler() {
    let diamond = "def left(n), do: leaf(n)
def right(n), do: leaf(n)
def join(n), do: left(n) + right(n)
def main(), do: IO.inspect(join(length(System.argv())))
";
    let source = |body: &str| format!("{diamond}def leaf(n), do: {body}\n");
    let closed = source("if n > 0, do: left(n - 1), else: n");
    let opened = source("n");
    let mut retained = Drive::source("diamond.fz", &closed).settle();
    let check = |settled: &mut super::super::drive_harness::Settled, cyclic| {
        let root = settled.root();
        settled
            .compiler_mut()
            .drive_root_backend_work_starts(root)
            .expect("build the diamond");
        let seed = ReachSeed::Entry(root);
        let graph = settled.world().executable_reach(&seed).expect("direct call graph");
        let named = |name| {
            graph
                .nodes
                .iter()
                .filter(|node| node.activation.function == settled.function(name, 1))
                .collect::<Vec<_>>()
        };
        let left = named("left");
        let right = named("right");
        let leaf = named("leaf");
        assert!(!left.is_empty() && !right.is_empty() && !leaf.is_empty());
        for branch in left.iter().chain(&right) {
            assert!(
                leaf.iter()
                    .any(|target| graph.reaches(branch, target, CallChain::Direct) == Some(true))
            );
        }
        assert_eq!(
            leaf.iter().any(|from| left
                .iter()
                .any(|to| graph.reaches(from, to, CallChain::Direct) == Some(true))),
            cyclic
        );
        assert!(leaf.iter().all(|from| {
            right
                .iter()
                .all(|to| graph.reaches(from, to, CallChain::Direct) == Some(false))
        }));
    };
    check(&mut retained, true);
    retained.compiler_mut().submit_code(CodeSubmission {
        name: Some("diamond.fz".into()),
        text: opened.clone(),
    });
    check(&mut retained, false);
    check(&mut Drive::source("diamond.fz", &opened).settle(), false);
}

#[test]
fn defining_an_uncalled_function_does_not_rebuild_the_entry_call_graph() {
    let drive = Drive::fixture(611);
    let graphs = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&graphs);
    drive.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveExecutableReach(ReachSeed::Entry(root)) = &completion.job {
                observed.borrow_mut().push(*root);
            }
        },
    );
    let mut retained = drive.settle();
    let root = retained.root();
    retained
        .compiler_mut()
        .drive_root_backend_work_starts(root)
        .expect("build the call chain");
    assert!(graphs.borrow().contains(&root));
    graphs.borrow_mut().clear();
    retained.compiler_mut().submit_code(CodeSubmission {
        name: Some("separate.fz".into()),
        text: "def unrelated(x), do: x + 1\n".into(),
    });
    retained
        .compiler_mut()
        .drive_root_backend_work_starts(root)
        .expect("rebuild after the independent definition");
    assert!(
        !graphs.borrow().contains(&root),
        "the unchanged call graph must retain its answer"
    );
}

#[test]
fn an_escaped_callable_is_in_the_graph_without_a_call_from_its_constructor() {
    let mut settled = Drive::source(
        "returned_callback.fz",
        "def plus(x), do: x + 1\ndef held(x), do: plus(x)\ndef main(), do: &held/1\n",
    )
    .settle();
    let root = settled.root();
    settled
        .compiler_mut()
        .drive_root_backend_work_starts(root)
        .expect("materialize the returned function");
    let seed = ReachSeed::Entry(root);
    let entry = seed.executable(settled.compiler_mut().world_mut());
    let graph = settled.world().executable_reach(&seed).expect("entry call graph");
    let held = graph
        .nodes
        .iter()
        .find(|e| e.activation.function == settled.function("held", 1))
        .expect("returned callable is an inventory member");
    for chain in [CallChain::Direct, CallChain::All] {
        assert_eq!(
            graph.reaches(&entry, held, chain),
            Some(false),
            "returning a callable does not invoke it"
        );
    }
}

#[test]
fn a_kept_body_edge_follows_its_interface_when_an_edit_opens_or_closes_the_cycle() {
    let source = |body| format!("def aa(n), do: zz(n)\ndef zz(n), do: {body}\ndef main(), do: aa(3)\n");
    let open = source("n + 1");
    let closed = source("if n == 0, do: 12, else: aa(n - 1)");
    let mut retained = Drive::source("cycle_edit.fz", &open).settle();
    let result = |settled: &mut super::super::drive_harness::Settled, expected| {
        let root = settled.root();
        assert_eq!(settled.compiler_mut().run_root_interp(root), Ok(expected));
        let program = settled.compiler().retained_backend_program(root);
        super::super::canon::canon_backend_program(settled.world(), &program)
    };
    result(&mut retained, 4);
    for (text, expected) in [(&closed, 12), (&open, 4), (&closed, 12)] {
        retained.compiler_mut().submit_code(CodeSubmission {
            name: Some("cycle_edit.fz".into()),
            text: text.clone(),
        });
        let mut fresh = Drive::source("cycle_edit.fz", text).settle();
        assert_eq!(result(&mut retained, expected), result(&mut fresh, expected));
    }
}
