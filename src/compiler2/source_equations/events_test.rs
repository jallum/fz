//! The stack solver's decisions, observed through its telemetry events while a
//! real program compiles and is edited.

use super::lower::{OperandPlace, StackProofFailure};
use super::routes::Reachable;
use crate::compiler2::drive::{ExecutionContext, Job};
use crate::compiler2::drive_harness::assert_resolved;
use crate::compiler2::pull::ProductSessions;
use crate::compiler2::{
    ActivationKey, DataError, ExecutableNeed, FunctionId, JobCompletion, Node, NodeId, StackLabel, Ty, World,
};
use crate::telemetry::ConfiguredTelemetry;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::time::Duration;

/// One `stack_seed.solved` event, as its handler read it.
#[derive(Clone, Debug)]
struct Solve {
    seed: String,
    refusal: Option<String>,
    awaited: Vec<String>,
}

/// One `stack_routes.solved` event: how many direct calls the route follows,
/// and the stacks it hands its receivers.
#[derive(Clone, Debug)]
struct RouteSolve {
    root: ActivationKey,
    links: usize,
    stacks: Vec<String>,
}

/// What the solver reported during one compile, and what `main` returned.
#[derive(Default)]
struct Log {
    families: BTreeSet<String>,
    solves: Vec<Solve>,
    routes: Vec<RouteSolve>,
    splits: Vec<(String, Vec<String>)>,
    woken: Vec<String>,
    dropped: Vec<String>,
    list_elements: BTreeSet<String>,
    systems: Vec<System>,
    answer: String,
}

/// One `stack_data.solving` event: how many equations the solve hands the
/// kernel, and how many of its rows say what an earlier row already said.
#[derive(Clone, Copy, Debug)]
struct System {
    equations: usize,
    repeated_rows: usize,
}

/// The rows among `live` that have the fields of an earlier row.
fn repeated_rows(live: &BTreeSet<NodeId>, nodes: &[Node]) -> usize {
    let mut written = BTreeSet::new();
    live.iter()
        .filter_map(|node| match &nodes[node.index()] {
            Node::Cons(head, tail) => Some(vec![*head, *tail]),
            Node::Tuple { fields, .. } => Some(fields.clone()),
            _ => None,
        })
        .filter(|row| !written.insert(row.clone()))
        .count()
}

/// The value an equation stands for, written as a type: a leaf by its type,
/// a tuple by its fields, a choice by its members in sorted order.
fn written(types: &fz_types::Types, nodes: &[Node], node: NodeId) -> String {
    let each =
        |members: &[NodeId]| -> Vec<String> { members.iter().map(|member| written(types, nodes, *member)).collect() };
    match &nodes[node.index()] {
        Node::Ground(ty) | Node::WholeKind(ty) => types.display(ty),
        Node::Tuple { fields, .. } => format!("{{{}}}", each(fields).join(", ")),
        Node::Alternatives(members) => {
            let mut members = each(members);
            members.sort();
            members.join(" | ")
        }
        other => other.shape().to_owned(),
    }
}

/// Every element some list equation of a data solve holds, each as `written`.
fn list_elements(types: &fz_types::Types, live: &BTreeSet<NodeId>, nodes: &[Node]) -> BTreeSet<String> {
    let mut pending: Vec<NodeId> = live
        .iter()
        .filter_map(|node| match &nodes[node.index()] {
            Node::Cons(head, _) => Some(*head),
            _ => None,
        })
        .collect();
    let mut elements = BTreeSet::new();
    while let Some(node) = pending.pop() {
        match &nodes[node.index()] {
            Node::Alternatives(members) => pending.extend(members),
            _ => {
                elements.insert(written(types, nodes, node));
            }
        }
    }
    elements
}

/// Records what each solver event shows, copying it out of the lent world at
/// the moment of the event, and the latest return type published for `main`.
struct SolverEvents {
    log: Rc<RefCell<Log>>,
    answer: Rc<RefCell<String>>,
}

fn name(world: &World, function: FunctionId) -> String {
    world.function_ref(function).source_name().unwrap_or("?").to_owned()
}

/// A refusal as the test reads it: an operand the solver could not label is
/// named by the function whose call holds it, the path to it through that
/// call's arguments, and the value the solver saw there.
fn refusal(world: &World, failure: &StackProofFailure) -> String {
    match failure {
        StackProofFailure::UnsupportedFiniteOperand {
            place: OperandPlace::Call { function, path, .. },
            value,
        } => format!("unlabeled {value:?} at {}{path:?}", name(world, *function)),
        other => format!("{other:?}"),
    }
}

fn row(world: &World, row: &[Ty]) -> String {
    row.iter()
        .map(|ty| world.types().display(ty))
        .collect::<Vec<_>>()
        .join(" ;; ")
}

impl SolverEvents {
    fn install(tel: &ConfiguredTelemetry) -> Self {
        let log = Rc::new(RefCell::new(Log::default()));
        let sink = log.clone();
        tel.attach_raw_event2::<World, FunctionId, _>(
            &["fz", "compiler2", "stack_family", "defined"],
            move |_, _, _, world, function| {
                sink.borrow_mut().families.insert(name(world, *function));
            },
        );
        let sink = log.clone();
        tel.attach_raw_event3::<World, ActivationKey, Vec<Ty>, _>(
            &["fz", "compiler2", "stack_seed", "solved"],
            move |_, _, _, world, entry, seed| {
                let solution = world
                    .stack_relations()
                    .solution(entry.function, seed)
                    .expect("a solved seed is stored");
                sink.borrow_mut().solves.push(Solve {
                    seed: row(world, seed),
                    refusal: solution.refusal().map(|failure| refusal(world, failure)),
                    awaited: solution
                        .pending(world)
                        .map(|wait| format!("{:?}", wait.fact()))
                        .collect(),
                });
            },
        );
        let sink = log.clone();
        tel.attach_raw_event3::<World, ActivationKey, Reachable, _>(
            &["fz", "compiler2", "stack_routes", "solved"],
            move |_, _, _, world, root, reach| {
                let stacks = reach
                    .rows()
                    .values()
                    .flatten()
                    .map(|routed| world.types().display(&routed.stack))
                    .collect();
                sink.borrow_mut().routes.push(RouteSolve {
                    root: root.clone(),
                    links: reach.links().len(),
                    stacks,
                });
            },
        );
        let sink = log.clone();
        tel.attach_raw_event3::<World, ActivationKey, crate::compiler2::ReceiverSplit, _>(
            &["fz", "compiler2", "stack_receiver", "split"],
            move |_, _, _, world, key, split| {
                let rows = split.rows.iter().map(|r| row(world, r)).collect();
                sink.borrow_mut().splits.push((name(world, key.function), rows));
            },
        );
        let sink = log.clone();
        tel.attach_raw_event2::<World, JobCompletion, _>(
            &["fz", "compiler2", "work_graph", "applied"],
            move |_, _, _, world, completion| {
                let mut log = sink.borrow_mut();
                for wake in &completion.step.wakes {
                    if let Job::AnalyzeActivation(key) = &wake.job {
                        log.woken.push(name(world, key.function));
                    }
                }
            },
        );
        let sink = log.clone();
        tel.attach_raw_event3::<FunctionId, DataError, Vec<StackLabel>, _>(
            &["fz", "compiler2", "stack_root", "dropped"],
            move |_, _, _, _, decline, labels| {
                sink.borrow_mut()
                    .dropped
                    .push(format!("{decline:?} {:?}", labels[decline.label().0]));
            },
        );
        let sink = log.clone();
        tel.attach_raw_event3::<fz_types::Types, BTreeSet<NodeId>, Vec<Node>, _>(
            &["fz", "compiler2", "stack_data", "solving"],
            move |_, _, _, types, live, nodes| {
                let mut log = sink.borrow_mut();
                log.list_elements.extend(list_elements(types, live, nodes));
                log.systems.push(System {
                    equations: live.len(),
                    repeated_rows: repeated_rows(live, nodes),
                });
            },
        );
        let answer = Rc::new(RefCell::new(String::new()));
        let sink = answer.clone();
        tel.attach_raw_event2::<World, ActivationKey, _>(
            &["fz", "compiler2", "return_type", "defined"],
            move |_, _, _, world, activation| {
                if name(world, activation.function) != "main" {
                    return;
                }
                if let Some(ty) = world.activation_return_evidence(activation) {
                    *sink.borrow_mut() = world.types().display(&ty);
                }
            },
        );
        Self { log, answer }
    }

    /// Everything recorded since the last call, with `main`'s current answer.
    fn take(&self) -> Log {
        let mut log = std::mem::take(&mut *self.log.borrow_mut());
        log.answer = self.answer.borrow().clone();
        log
    }
}

/// One compile: the files submitted (or resubmitted) before it runs.
type Step<'a> = &'a [(&'a str, &'a str)];

/// Submits each step's files and compiles `main`, returning what the solver
/// reported during each compile.
fn compile_steps(steps: &[Step<'_>]) -> Vec<Log> {
    let tel = ConfiguredTelemetry::new();
    let events = SolverEvents::install(&tel);
    let mut world = World::new();
    let mut rooted = false;
    let mut logs = Vec::new();
    for step in steps {
        for (file, source) in *step {
            world.submit_code(Some((*file).to_owned()), (*source).to_owned());
        }
        if !std::mem::replace(&mut rooted, true) {
            world.submit_root(None, "main".to_owned(), 0, ExecutableNeed::Value);
        }
        assert_resolved(ExecutionContext::new(&mut world, &tel).drive(), "compile step");
        logs.push(events.take());
    }
    logs
}

fn main_calling(body: &str) -> String {
    format!("def main(), do: {body}\n")
}

const TWO_SEEDS: &str = r#"defmodule Frames do
  def walk(<<_::1, rest::bits>>, :seed_short, _, stack), do: check(rest, :finish, :short, [:frame, :saved | stack])
  def walk(<<_::1, rest::bits>>, :seed_long, _, stack), do: check(rest, :grow, :long, [:frame, :saved | stack])
  def walk(<<_::1, rest::bits>>, :grow, flag, stack), do: check(rest, :finish, flag, [:frame, :saved | stack])

  def check(_, :finish, flag, [:frame, :saved | _] = stack), do: finish(flag, stack)
  def check(rest, :grow, flag, stack), do: walk(rest, :grow, flag, stack)
  def check(rest, :pop, flag, [:frame, :saved | tail]), do: walk(rest, :grow, flag, tail)

  def finish(:short, [:frame, :saved]), do: :short
  def finish(:short, [:frame, :saved, :frame, :saved | _]), do: :wrong_short
  def finish(:long, [:frame, :saved, :frame, :saved]), do: :long
  def finish(:long, [:frame, :saved]), do: :wrong_long
end

defmodule Publishers do
  def short_seed(), do: Frames.walk(<<0, 0>>, :seed_short, :initial, [])
  def long_seed(), do: Frames.walk(<<128, 0>>, :seed_long, :initial, [])
end
"#;

/// A seed is an origin of the stacks its cycle receives only while some caller
/// still supplies it. Withdrawing the long seed re-runs the analyses it reached,
/// and they find no seed to solve from; restoring it solves it again and its
/// stacks come back.
#[test]
fn withdrawing_a_seed_leaves_its_receivers_without_solver_rows_until_it_returns() {
    let both = main_calling("{Publishers.short_seed(), Publishers.long_seed()}");
    let short = main_calling("Publishers.short_seed()");
    let logs = compile_steps(&[
        &[("frames.fz", TWO_SEEDS), ("main.fz", &both)],
        &[("main.fz", &short)],
        &[("main.fz", &both)],
    ]);
    let long_rows = |log: &Log| {
        log.splits
            .iter()
            .any(|(function, rows)| function == "check" && rows.iter().any(|row| row.contains(":long")))
    };
    let solved = |log: &Log, seed: &str| log.solves.iter().any(|solve| solve.seed.contains(seed));
    let [first, withdrawn, restored] = logs.as_slice() else {
        panic!("three compiles")
    };

    assert!(solved(first, ":seed_long") && solved(first, ":seed_short"));
    assert!(long_rows(first), "check receives the long seed's stacks");
    assert_eq!(first.answer, "{:short, :long}");

    assert!(
        withdrawn.woken.iter().any(|function| function == "check"),
        "the withdrawal reaches the receivers"
    );
    assert!(
        withdrawn.solves.is_empty(),
        "nothing is left to solve from: {:?}",
        withdrawn.solves
    );
    assert!(!long_rows(withdrawn), "no receiver keeps rows from the withdrawn seed");
    assert_eq!(withdrawn.answer, ":short");

    assert!(solved(restored, ":seed_long"), "the restored seed is solved again");
    assert!(long_rows(restored), "its stacks reach check again");
    assert_eq!(restored.answer, "{:short, :long}");
}

const FRAMES: &str = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, s), do: push_a(rest, s)
  def scan(<<1, rest::binary>>, s), do: push_b(rest, s)
  def scan(<<2, rest::binary>>, [:a, :m | s]), do: scan(rest, s)
  def scan(<<3, rest::binary>>, [:b, :n | s]), do: scan(rest, s)
  def scan(<<>>, [:a, :n | _]), do: :mixed
  def scan(<<>>, _), do: :done
  def push_a(rest, s), do: scan(rest, [:a, :m | s])
  def push_b(rest, s), do: scan(rest, [:b, :n | s])
end
"#;

/// A seed's solution stands while nothing it read changes: withdrawing and
/// restoring the caller that supplies it does not solve it again, and editing
/// a push in the cycle does.
#[test]
fn a_seed_solution_is_reused_until_what_it_read_changes() {
    let seeded = main_calling("Frames.scan(<<0, 1, 3>>, [])");
    let unseeded = main_calling(":nothing");
    let pushes_c = FRAMES.replace("[:a, :m | s])\n", "[:c, :m | s])\n");
    let logs = compile_steps(&[
        &[("frames.fz", FRAMES), ("main.fz", &seeded)],
        &[("main.fz", &unseeded)],
        &[("main.fz", &seeded)],
        &[("frames.fz", &pushes_c)],
    ]);
    let [first, withdrawn, restored, edited] = logs.as_slice() else {
        panic!("four compiles")
    };
    assert_eq!(first.families, ["push_a", "push_b", "scan"].map(String::from).into());
    assert_eq!(first.solves.len(), 1);
    assert_eq!(first.solves[0].refusal, None);
    assert_eq!(first.answer, ":done");
    assert!(withdrawn.solves.is_empty());
    assert!(restored.solves.is_empty(), "the stored solution is still current");
    assert_eq!(restored.answer, ":done");
    assert!(!edited.solves.is_empty(), "an edited push is solved again");
}

/// A stack written as a literal list is a seed the solver starts from: the
/// call keeps the literal's cells, so the seed is that exact list, it is solved
/// without a refusal, and the solver's rows still keep `:mixed` unreachable.
/// Editing the literal into a running world seeds the cycle again.
#[test]
fn a_literal_list_seed_is_solved_from_its_cells() {
    let empty = main_calling("Frames.scan(<<0, 1, 3>>, [])");
    let top = main_calling("Frames.scan(<<0, 1, 3>>, [:top])");
    let logs = compile_steps(&[&[("frames.fz", FRAMES), ("main.fz", &empty)], &[("main.fz", &top)]]);
    let [first, edited] = logs.as_slice() else {
        panic!("two compiles")
    };
    assert_eq!(first.answer, ":done");
    let solve = edited
        .solves
        .iter()
        .find(|solve| solve.seed.contains(":top"))
        .unwrap_or_else(|| panic!("the literal seed is solved: {:?}", edited.solves));
    assert_eq!(solve.refusal, None, "{solve:?}");
    assert_eq!(edited.answer, ":done", "the solver's rows keep :mixed unreachable");
}

const EDIT_ROUTE: &str = r#"defmodule EditRoute do
  def walk(<<1, rest::binary>>, :walk, stack), do: check(rest, :scan, [:frame, :a | stack])
  def walk(<<0, rest::binary>>, :walk, stack), do: check(rest, :finish, [:done, :saved | stack])

  def check(rest, :scan, stack), do: walk(rest, :walk, stack)
  def check(rest, :pop, [:frame, _ | tail]), do: walk(rest, :walk, tail)
  def check(<<>>, :finish, [:done, :saved | tail]), do: finish(tail)

  def finish([:frame, :a | _]), do: :eleven
  def finish([:frame, :b | _]), do: :twenty_two
  def finish([]), do: :thirty_three
end
"#;

/// A route is solved again when a push it carries changes, even though the
/// direct calls it follows stay the same, and its last rows carry exactly the
/// cells the edited push writes. An edit compiled into a running world answers
/// what a fresh compile of the same source does.
#[test]
fn a_changed_push_is_routed_again_at_the_same_links() {
    let push = "check(rest, :scan, [:frame, :a | stack])";
    let push_b = EDIT_ROUTE.replace(push, "check(rest, :scan, [:frame, :b | stack])");
    let no_push = EDIT_ROUTE.replace(push, "check(rest, :scan, stack)");
    let main = main_calling("EditRoute.walk(<<1, 0>>, :walk, [])");
    let edits = [EDIT_ROUTE, push_b.as_str(), no_push.as_str(), EDIT_ROUTE];
    let carries = |log: &Log, cell: &str| {
        log.routes
            .last()
            .is_some_and(|route| route.stacks.iter().any(|stack| stack.contains(cell)))
    };
    let cells = [(true, false), (false, true), (false, false), (true, false)];

    let steps = edits.map(|source| [("route.fz", source), ("main.fz", main.as_str())]);
    let retained = compile_steps(&steps.each_ref().map(|step| step.as_slice()));
    for (index, log) in retained.iter().enumerate() {
        let fresh = compile_steps(&[&steps[index]]).remove(0);
        assert_eq!(log.answer, fresh.answer, "edit {index} answers as a fresh compile");
        assert_eq!(
            (carries(log, ":a"), carries(log, ":b")),
            cells[index],
            "edit {index} last routes the cells its push writes: {:#?}",
            log.routes
        );
    }

    let [push_a, push_b, ..] = retained.as_slice() else {
        panic!("four compiles")
    };
    assert!(
        push_b.routes.iter().any(|after| {
            after.stacks.iter().any(|stack| stack.contains(":b"))
                && push_a
                    .routes
                    .iter()
                    .any(|before| before.root == after.root && before.links == after.links)
        }),
        "the edited push is routed again over the links it had before: {:?} then {:?}",
        push_a.routes,
        push_b.routes
    );
}

/// A stack proof that needs a library module's interface reports the wait, and
/// is solved once the interface arrives.
#[test]
fn a_stack_proof_waiting_on_an_interface_reports_what_it_awaits() {
    const LIBRARY_CALL: &str = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, acc, s), do: push_a(rest, acc, s)
  def scan(<<1, rest::binary>>, acc, s), do: push_b(rest, acc, s)
  def scan(<<2, rest::binary>>, acc, [:a, :m | s]), do: scan(rest, :lists.reverse(acc), s)
  def scan(<<3, rest::binary>>, acc, [:b, :n | s]), do: scan(rest, :lists.reverse(acc), s)
  def scan(<<>>, _, [:a, :n | _]), do: :mixed
  def scan(<<>>, _, _), do: :done
  def push_a(rest, acc, s), do: scan(rest, [1 | acc], [:a, :m | s])
  def push_b(rest, acc, s), do: scan(rest, [2 | acc], [:b, :n | s])
end
"#;
    let main = main_calling("Frames.scan(<<0, 1, 3>>, [], [])");
    let [log] = compile_steps(&[&[("frames.fz", LIBRARY_CALL), ("main.fz", &main)]])
        .try_into()
        .unwrap_or_else(|_| panic!("one compile"));
    let first = log.solves.first().expect("the seed is solved");
    assert!(
        first.awaited.iter().any(|fact| fact.contains("ModuleInterface")),
        "the first attempt waits on a module interface: {first:?}"
    );
    let last = log.solves.last().expect("the seed is solved");
    assert_eq!((&last.refusal, last.awaited.len()), (&None, 0), "{last:?}");
    assert_eq!(log.answer, ":done");
}

const OBJECT_DECODER: &str = r#"defmodule D do
  def decode(bin), do: value(bin, [], [:top])

  def value(<<"[", rest::bits>>, acc, stack), do: value(rest, [], [:array, acc | stack])
  def value(<<"{", rest::bits>>, acc, stack), do: key(rest, [], [:object, acc | stack])
  def value(<<"1", rest::bits>>, acc, stack), do: continue(rest, acc, stack, 1)

  def key(<<"k", rest::bits>>, acc, stack), do: value(rest, acc, ["k" | stack])

  def continue(rest, acc, [:top], value), do: {value, acc, rest}
  def continue(rest, acc, [:array | _] = stack, value), do: array_push(rest, acc, stack, value)
  def continue(rest, acc, [key | stack], value), do: object_push(rest, acc, stack, value, key)

  def array_push(<<",", rest::bits>>, acc, stack, value), do: value(rest, [value | acc], stack)

  def array_push(<<"]", rest::bits>>, acc, [_, old | stack], value),
    do: continue(rest, old, stack, :lists.reverse([value | acc]))

  def object_push(<<",", rest::bits>>, acc, stack, value, key), do: key(rest, [{{key}, value} | acc], stack)

  def object_push(<<"}", rest::bits>>, acc, [_, old | stack], value, key),
    do: continue(rest, old, stack, :maps.from_list([{{key}, value} | acc]))
end
"#;

/// A stack root needing a label the solver cannot type is dropped, and the
/// drop names the decline behind it. A decoder that saves its unfinished
/// array or object in the stack drops the roots whose saved value is an
/// object built by `:maps.from_list` from pairs keyed by tuples: a key the
/// solver types only when it is one type, not an equation of its own. The
/// stack-only frames drop nothing.
#[test]
fn a_dropped_stack_root_names_the_decline_behind_it() {
    let frames = compile_steps(&[&[
        ("frames.fz", FRAMES),
        ("main.fz", &main_calling("Frames.scan(<<0, 1, 3>>, [])")),
    ]]);
    let decoder = compile_steps(&[&[
        ("decoder.fz", OBJECT_DECODER),
        ("main.fz", &main_calling(r#"D.decode("[1,{k1},[1]]")"#)),
    ]]);
    assert_eq!(frames[0].dropped, Vec::<String>::new());
    let dropped = &decoder[0].dropped;
    assert!(!dropped.is_empty(), "the object frames' roots are dropped");
    assert!(
        dropped
            .iter()
            .all(|drop| drop.starts_with("Unsupported(") && drop.ends_with(" Site(Primitive(FromList))")),
        "each drop names the map site, not a cell that holds it: {dropped:?}"
    );
}

/// A frame that saves a map keeps its roots: the map an object decoder builds
/// by `:maps.from_list` from binary-keyed pairs, and a map literal saved as a
/// value, each type as the map they build, so no root needs a label the
/// solver cannot type.
#[test]
fn a_frame_that_saves_a_map_keeps_its_roots() {
    let binary_keys = OBJECT_DECODER.replace("[{{key}, value} | acc]", "[{key, value} | acc]");
    let map_values = binary_keys.replace("continue(rest, acc, stack, 1)", "continue(rest, acc, stack, %{f: 1})");
    for decoder in [&binary_keys, &map_values] {
        let [log]: [Log; 1] = compile_steps(&[&[
            ("decoder.fz", decoder),
            ("main.fz", &main_calling(r#"D.decode("[1,{k1},[1]]")"#)),
        ]])
        .try_into()
        .unwrap_or_else(|_| panic!("one compile"));
        assert_eq!(log.dropped, Vec::<String>::new(), "no root is dropped");
    }
}

const SAVES_A_CALL: &str = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, s), do: scan(rest, [box(1) | s])
  def scan(<<1, rest::binary>>, [_ | s]), do: scan(rest, s)
  def scan(<<>>, _), do: :done
  def box(x), do: {x}
end
"#;

/// A seed the solver refuses names the operand it could not label. The frame
/// this cycle pushes saves what `box/1` returns: a call the solver does not
/// follow, to a function that declares no contract. The refusal points at the
/// call that pushes it: `scan`'s recursive call, its second argument (the
/// stack), first cell.
#[test]
fn a_refused_seed_names_the_operand_it_could_not_label() {
    let [log]: [Log; 1] = compile_steps(&[&[
        ("frames.fz", SAVES_A_CALL),
        ("main.fz", &main_calling("Frames.scan(<<0, 1>>, [])")),
    ]])
    .try_into()
    .unwrap_or_else(|_| panic!("one compile"));
    let refusals = log
        .solves
        .iter()
        .filter_map(|solve| solve.refusal.as_deref())
        .collect::<Vec<_>>();
    assert_eq!(refusals, ["unlabeled Opaque at scan[1, 0]"], "{:?}", log.solves);
}

/// A frame that saves what a specified call returns is labeled by the call's
/// contract. `Map.new/1` is declared to return a map, so once that contract is
/// read the seed is solved and the cycle's routes bound its stack; an attempt
/// made before the contract exists waits for it. Without the label the seed is
/// refused and the receivers climb on evidence until the drive gives up; the
/// timeout only keeps that failure from hanging the test.
#[test]
fn a_frame_that_saves_a_specified_call_is_labeled_by_its_contract() {
    let saves_a_map = FRAMES.replace("[:a, :m | s])\n", "[:a, Map.new([{:k, 1}]) | s])\n");
    let tel = ConfiguredTelemetry::new();
    let events = SolverEvents::install(&tel);
    let mut world = World::new();
    world.submit_code(Some("frames.fz".to_owned()), saves_a_map);
    world.submit_code(Some("main.fz".to_owned()), main_calling("Frames.scan(<<0, 1, 3>>, [])"));
    world.submit_root(None, "main".to_owned(), 0, ExecutableNeed::Value);
    let outcome = ExecutionContext::drive_standalone(
        &mut world,
        &tel,
        &mut ProductSessions::default(),
        Some(Duration::from_secs(10)),
    );
    let log = events.take();
    let last = log.solves.last().expect("the seed is solved");
    assert_eq!((&last.refusal, last.awaited.len()), (&None, 0), "{:?}", log.solves);
    assert!(
        log.solves
            .iter()
            .all(|solve| solve.refusal.is_none() || !solve.awaited.is_empty()),
        "an attempt refused before the contract existed waits for it: {:?}",
        log.solves
    );
    assert_resolved(outcome, "a cycle whose frame saves a map");
}

const TUPLE_FRAMES: &str = r#"defmodule Tuples do
  def scan(<<0, rest::binary>>, acc, s), do: scan(rest, :fresh, [{:a, acc} | s])
  def scan(<<1, rest::binary>>, _, [{_, old} | s]), do: scan(rest, old, s)
  def scan(<<>>, acc, _), do: acc
end
"#;

/// A field read out of a popped frame is a projection of that frame, not a
/// value the solver cannot follow. This cycle saves its accumulator in a
/// `{tag, acc}` frame and restores it from the frame's second field, so the
/// seed is solved with the restored value typed as what was saved.
#[test]
fn a_field_of_a_popped_frame_is_a_projection_of_it() {
    let [log]: [Log; 1] = compile_steps(&[&[
        ("tuples.fz", TUPLE_FRAMES),
        ("main.fz", &main_calling("Tuples.scan(<<0, 1>>, :x, [])")),
    ]])
    .try_into()
    .unwrap_or_else(|_| panic!("one compile"));
    let last = log.solves.last().expect("the seed is solved");
    assert_eq!((&last.refusal, last.awaited.len()), (&None, 0), "{:?}", log.solves);
    assert_eq!(log.dropped, Vec::<String>::new(), "no root is dropped");
}

const TAGGED_FRAMES: &str = r#"defmodule Tagged do
  def scan(<<0, rest::binary>>, out, s), do: scan(rest, out, [{:a, 1} | s])
  def scan(<<1, rest::binary>>, out, s), do: scan(rest, out, [{:b, 2} | s])
  def scan(<<2, rest::binary>>, out, [{:a, _} | s]), do: scan(rest, out, s)
  def scan(<<2, rest::binary>>, out, [other | s]), do: keep(rest, out, other, s)
  def scan(<<>>, out, _), do: out
  def keep(rest, out, kept, s), do: scan(rest, [kept | out], s)
end
"#;

/// A clause head that reads a frame's tag tests a field of the stack's top
/// cell, and that test decides which frames reach the clause. Here the third
/// clause of `scan` takes every `{:a, _}` frame, so the fourth passes `keep`
/// only `{:b, _}` frames, and the list `keep` builds holds nothing else.
#[test]
fn a_test_on_a_frames_tag_decides_which_frames_reach_the_clause() {
    let [log]: [Log; 1] = compile_steps(&[&[
        ("tagged.fz", TAGGED_FRAMES),
        ("main.fz", &main_calling("Tagged.scan(<<0, 1, 2, 2>>, [], [])")),
    ]])
    .try_into()
    .unwrap_or_else(|_| panic!("one compile"));
    let last = log.solves.last().expect("the seed is solved");
    assert_eq!((&last.refusal, last.awaited.len()), (&None, 0), "{:?}", log.solves);
    assert_eq!(log.list_elements, BTreeSet::from(["{:b, int}".to_owned()]));
}

const EITHER_TAG: &str = r#"defmodule Either do
  def scan(<<0, flag, rest::binary>>, out, s) do
    tag = if flag == 0, do: :a, else: :b
    scan(rest, out, [{tag, 1} | s])
  end

  def scan(<<2, rest::binary>>, out, [{:a, _} = top | s]), do: keep(rest, out, {:took, top}, s)
  def scan(<<2, rest::binary>>, out, [other | s]), do: keep(rest, out, other, s)
  def scan(<<>>, out, _), do: out
  def keep(rest, out, kept, s), do: scan(rest, [kept | out], s)
end
"#;

/// One push can be reached with different operands: this one writes `:a` or
/// `:b` as its frame's tag, depending on a byte. Such a frame answers a tag
/// test only where every way of building it agrees, so the test for `:a`
/// leaves it on both sides: `keep` is passed frames of both tags from the
/// clause that takes `:a` frames and from the clause after it.
#[test]
fn a_frame_built_two_ways_answers_only_what_both_agree_on() {
    let [log]: [Log; 1] = compile_steps(&[&[
        ("either.fz", EITHER_TAG),
        ("main.fz", &main_calling("Either.scan(<<0, 0, 0, 1, 2, 2>>, [], [])")),
    ]])
    .try_into()
    .unwrap_or_else(|_| panic!("one compile"));
    let last = log.solves.last().expect("the seed is solved");
    assert_eq!((&last.refusal, last.awaited.len()), (&None, 0), "{:?}", log.solves);
    let both_sides = ["{:a | :b, int}", "{:took, {:a | :b, int}}"];
    assert_eq!(log.list_elements, BTreeSet::from(both_sides.map(str::to_owned)));
}

const TUPLE_FRAME_ARRAYS: &str = r#"defmodule D do
  def decode(bin), do: value(bin, [], [:top])

  def value(<<"[", rest::bits>>, acc, stack), do: value(rest, [], [{:array, acc} | stack])
  def value(<<"1", rest::bits>>, acc, stack), do: continue(rest, acc, stack, 1)

  def continue(rest, acc, [:top], value), do: {value, acc, rest}
  def continue(rest, acc, [{:array, _} | _] = stack, value), do: array_push(rest, acc, stack, value)

  def array_push(<<",", rest::bits>>, acc, stack, value), do: value(rest, [value | acc], stack)

  def array_push(<<"]", rest::bits>>, acc, [{_, old} | stack], value),
    do: continue(rest, old, stack, :lists.reverse([value | acc]))
end
"#;

/// An operation reads its operand after every operation inside that operand
/// has been worked out, whatever order the solver met them in. Each array
/// here reverses a list whose tail is a field of a popped frame, so the
/// reversal reads that field's answer and no root is dropped.
#[test]
fn an_operation_reads_the_operations_inside_its_operand_resolved() {
    let [log]: [Log; 1] = compile_steps(&[&[
        ("d.fz", TUPLE_FRAME_ARRAYS),
        ("main.fz", &main_calling("D.decode(\"[1,[1],1]\")")),
    ]])
    .try_into()
    .unwrap_or_else(|_| panic!("one compile"));
    let last = log.solves.last().expect("the seed is solved");
    assert_eq!((&last.refusal, last.awaited.len()), (&None, 0), "{:?}", log.solves);
    assert_eq!(log.dropped, Vec::<String>::new(), "no root is dropped");
}

const NESTING_DECODER: &str = r#"defmodule J do
  def value(<<byte, rest::bits>>, acc, stack) when byte == 32, do: value(rest, acc, stack)
  def value(<<?1, rest::bits>>, acc, stack), do: continue(rest, acc, stack, 1)
  def value(<<?[, rest::bits>>, acc, stack), do: array_start(rest, acc, stack)
  def value(<<?{, rest::bits>>, acc, stack), do: object_start(rest, acc, stack)
  def value(_, acc, stack), do: {:continue, {<<>>, acc, stack}}

  def array_start(<<?], rest::bits>>, acc, stack), do: continue(rest, acc, stack, [])
  def array_start(rest, acc, stack), do: value(rest, [], [:array, acc | stack])

  def array_push(<<?], rest::bits>>, acc0, stack0, value) do
    acc = [value | acc0]
    [_, old_acc | stack] = stack0
    continue(rest, old_acc, stack, :lists.reverse(acc))
  end
  def array_push(<<?,, rest::bits>>, acc, stack, value), do: value(rest, [value | acc], stack)
  def array_push(_, acc, stack, value), do: {:continue, {<<>>, acc, stack, value}}

  def object_start(<<?}, rest::bits>>, acc, stack), do: continue(rest, acc, stack, %{})
  def object_start(<<?", rest::bits>>, old_acc, stack0), do: key(rest, [], [:object, old_acc | stack0])
  def object_start(_, acc, stack), do: {:continue, {<<>>, acc, stack}}

  def key(<<?", rest::bits>>, acc, stack), do: object_value(rest, acc, stack, "k")
  def key(_, acc, stack), do: {:continue, {<<>>, acc, stack}}

  def object_value(<<?:, rest::bits>>, acc, stack, key), do: value(rest, acc, [key | stack])
  def object_value(_, acc, stack, _), do: {:continue, {<<>>, acc, stack}}

  def object_push(<<?}, rest::bits>>, acc0, stack0, value, key) do
    acc = [{key, value} | acc0]
    [_, old_acc | stack] = stack0
    continue(rest, old_acc, stack, :maps.from_list(acc))
  end
  def object_push(<<?,, rest::bits>>, acc0, stack, value, key), do: key(rest, [{key, value} | acc0], stack)
  def object_push(_, acc, stack, _, _), do: {:continue, {<<>>, acc, stack}}

  def continue(rest, acc, stack0, value) do
    case stack0 do
      [] -> {value, acc, rest}
      [:array | _] -> array_push(rest, acc, stack0, value)
      [:object | _] -> object_value(rest, acc, stack0, value)
      [key | stack] -> object_push(rest, acc, stack, value, key)
    end
  end
end
"#;

/// A decoder whose accumulator and stack nest through each other reaches each
/// of its constructors on many paths. The system its last data solve hands
/// the kernel writes each row once, so it stays small: no row repeats an
/// earlier one, and the whole system is at most 18 equations.
#[test]
fn a_row_reached_on_many_paths_is_written_once() {
    let [log]: [Log; 1] = compile_steps(&[&[
        ("j.fz", NESTING_DECODER),
        ("main.fz", &main_calling(r#"J.value("[1,{\"k\":[1]}]", [], [])"#)),
    ]])
    .try_into()
    .unwrap_or_else(|_| panic!("one compile"));
    let last = log.systems.last().expect("the decoder's data is solved");
    assert_eq!(last.repeated_rows, 0, "{:?}", log.systems);
    assert!(last.equations <= 18, "{:?}", log.systems);
}
