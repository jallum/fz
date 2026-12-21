//! The executable-scoped transport facts: what a job reads, when its fact
//! reports a change, and which side of a recursion cuts.

use std::cell::RefCell;
use std::rc::Rc;

use crate::compiler2::identity::ExecutableNeed;
use crate::compiler2::jobs::transport::return_edge_is_cut;
use crate::compiler2::world::{JobCompletion, World};
use crate::compiler2::{CodeSubmission, Compiler2, FactKey, Job, RootSubmission, TransportLayoutPart};
use crate::fast_hash::HashSet;
use crate::telemetry::ConfiguredTelemetry;

/// One job run as the work graph recorded it: what the run stood on.
#[derive(Clone)]
struct Run {
    job: Job,
    reads: HashSet<FactKey>,
}

struct Observed {
    compiler: Compiler2<ConfiguredTelemetry>,
    runs: Rc<RefCell<Vec<Run>>>,
}

impl Observed {
    fn new(text: &str) -> (Self, crate::compiler2::RootId) {
        let tel = ConfiguredTelemetry::new();
        let runs = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&runs);
        tel.attach_raw_event2::<World, JobCompletion, _>(
            &["fz", "compiler2", "work_graph", "applied"],
            move |_, _, _, world, completion| {
                let reads = world
                    .job_reads(&completion.job)
                    .iter()
                    .map(|read| read.fact().clone())
                    .collect();
                sink.borrow_mut().push(Run {
                    job: completion.job.clone(),
                    reads,
                });
            },
        );
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("transport_layouts.fz".to_string()),
            text: text.to_string(),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        (Self { compiler, runs }, root)
    }

    fn runs(&self) -> Vec<Run> {
        self.runs.borrow().clone()
    }
}

/// The last run of every job `select` names, in job order of first appearance.
fn last_runs(runs: &[Run], select: impl Fn(&Job) -> bool) -> Vec<Run> {
    let mut last: Vec<Run> = Vec::new();
    for run in runs.iter().filter(|run| select(&run.job)) {
        match last.iter_mut().find(|known| known.job == run.job) {
            Some(known) => *known = run.clone(),
            None => last.push(run.clone()),
        }
    }
    last
}

/// Another executable's return is one read of that executable's return fact,
/// and a body is never read from outside its executable: no job stands on a
/// foreign body, and a body job reads foreign inputs and returns only.
#[test]
fn a_foreign_return_is_one_read_of_the_fact_that_publishes_it() {
    let (mut observed, root) = Observed::new(
        "def a(x), do: x + 1\ndef b(x), do: {x, x}\ndef main() do\n  x = a(1)\n  y = b(2)\n  {x, y, x, y}\nend\n",
    );
    let main = observed.compiler.root_function(root);
    observed.compiler.compile_root_jit(root).expect("compiles");
    let runs = observed.runs();

    let main_return = last_runs(
        &runs,
        |job| matches!(job, Job::DeriveTransportLayout(executable, TransportLayoutPart::Return) if executable.activation.function == main),
    );
    assert_eq!(main_return.len(), 1, "main has one return job");
    let foreign_returns = main_return[0]
        .reads
        .iter()
        .filter(|fact| matches!(fact, FactKey::TransportReturn(read) if read.activation.function != main))
        .count();
    assert_eq!(
        foreign_returns, 2,
        "main's return stands on the returns of `a` and of `b`, one read each, however often it calls them"
    );

    for run in last_runs(&runs, |job| transport_job_owner(job).is_some()) {
        let owner = transport_job_owner(&run.job).expect("selected only transport jobs");
        let foreign_bodies = run
            .reads
            .iter()
            .filter(|fact| matches!(fact, FactKey::TransportBody(read) if read != owner))
            .collect::<Vec<_>>();
        assert!(
            foreign_bodies.is_empty(),
            "{:?} stands on another executable's body: {foreign_bodies:?}",
            run.job
        );
    }
}

/// A return fact reports a change only when its layout differs, so what reads
/// it is woken only by a layout that moved: republishing the layout it already
/// holds changes nothing, and a different layout does.
#[test]
fn a_return_reports_a_change_only_when_its_layout_differs() {
    use crate::compiler2::artifact::TransportLayouts;
    use crate::compiler2::identity::{ModuleId, RootId};
    use crate::compiler2::transport::{ExecutableSymbol, LaneDescr, ShapeDescr, TransportClass, TransportPosition};
    use crate::compiler2::{ActivationKey, ExecutableKey};
    use std::rc::Rc;

    let mut world = World::new();
    let int = world.types_mut().int();
    let atom = world.types_mut().atom();
    let function = world.reference_function(ModuleId::GLOBAL, "callee", 1);
    let activation = ActivationKey::from_inputs(RootId::for_test(1), function, &[int], world.types_mut());
    let executable = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };
    let position = TransportPosition::ExecutableReturn {
        executable: ExecutableSymbol::new(&executable),
    };
    let mut layout_of = |ty| {
        let lane = world.intern_lane(LaneDescr {
            ty,
            class: TransportClass::Value,
        });
        crate::compiler2::pull::TransportLayout::structural(world.intern_shape(ShapeDescr::Lane(lane)))
    };
    let (as_int, as_atom) = (layout_of(int), layout_of(atom));
    let publish = |world: &mut World, layout| {
        world.define_transport_return(
            executable.clone(),
            Rc::new(TransportLayouts::from_iter([(position.clone(), layout)])),
        )
    };

    assert!(publish(&mut world, as_int), "the first publication is a change");
    assert!(
        !publish(&mut world, as_int),
        "republishing the layouts already held reports nothing changed"
    );
    assert!(publish(&mut world, as_atom), "a different layout is a change");
}

/// In a recursion the two returns do not wait on each other: the side the typed
/// origin order names cuts its edge and does not read the other's return, and
/// the other side reads it.
#[test]
fn the_return_edge_of_a_recursion_is_cut_on_the_side_typed_origin_names() {
    use crate::compiler2::identity::ModuleId;
    let (mut observed, root) = Observed::new(
        "def even(n), do: if n == 0, do: true, else: odd(n - 1)\n\
         def odd(n), do: if n == 0, do: false, else: even(n - 1)\n\
         def main(), do: even(4)\n",
    );
    let main = observed.compiler.root_function(root);
    observed.compiler.compile_root_jit(root).expect("compiles");
    let runs = observed.runs();

    let returns = last_runs(
        &runs,
        |job| matches!(job, Job::DeriveTransportLayout(executable, TransportLayoutPart::Return) if executable.activation.function != main),
    );
    let function_of = |run: &Run| match &run.job {
        Job::DeriveTransportLayout(executable, TransportLayoutPart::Return) => executable.activation.function,
        other => unreachable!("selected only return jobs: {other:?}"),
    };
    let world = observed.compiler.world_mut();
    let (first, second) = (
        world.reference_function(ModuleId::GLOBAL, "even", 1),
        world.reference_function(ModuleId::GLOBAL, "odd", 1),
    );
    let reads = |owner, callee| {
        returns.iter().filter(|run| function_of(run) == owner).any(|run| {
            run.reads
                .iter()
                .any(|read| matches!(read, FactKey::TransportReturn(read) if read.activation.function == callee))
        })
    };
    let types = observed.compiler.world().types();
    for (owner, callee) in [(first, second), (second, first)] {
        assert_eq!(
            reads(owner, callee),
            !return_edge_is_cut(types, callee, owner),
            "{owner:?} reads {callee:?}'s return exactly when typed origin keeps the edge"
        );
    }
    assert_ne!(
        reads(first, second),
        reads(second, first),
        "exactly one side of the recursion reads the other; the other side cuts its edge"
    );
}

/// The executable a transport job derives a fact of.
fn transport_job_owner(job: &Job) -> Option<&crate::compiler2::ExecutableKey> {
    match job {
        Job::DeriveTransportLayout(executable, _) => Some(executable),
        _ => None,
    }
}

/// The executable whose input layouts or return layout a fact holds.
fn interface_fact_owner(fact: &FactKey) -> Option<&crate::compiler2::ExecutableKey> {
    match fact {
        FactKey::TransportInputs(executable) | FactKey::TransportReturn(executable) => Some(executable),
        _ => None,
    }
}

/// The inputs and returns of other executables that the input and return jobs
/// read, by function.
fn interface_edges(runs: &[Run]) -> Vec<(crate::compiler2::FunctionId, crate::compiler2::FunctionId)> {
    last_runs(runs, |job| {
        matches!(
            job,
            Job::DeriveTransportLayout(_, TransportLayoutPart::Inputs | TransportLayoutPart::Return)
        )
    })
    .iter()
    .flat_map(|run| {
        let owner = transport_job_owner(&run.job).expect("selected only input and return jobs");
        run.reads
            .iter()
            .filter_map(interface_fact_owner)
            .filter(move |callee| *callee != owner)
            .map(move |callee| (owner.activation.function, callee.activation.function))
            .collect::<Vec<_>>()
    })
    .collect()
}

/// Two lambdas that capture one another's calls wait on each other's
/// interfaces; the cycle settles and the program compiles.
#[test]
fn lambdas_capturing_each_others_calls_settle_though_their_interfaces_wait_on_each_other() {
    let (mut observed, root) = Observed::new(
        "def swap(0, a, _b), do: a\n\
         def swap(n, a, b), do: swap(n - 1, fn x -> b.(x) end, fn y -> a.(y) end)\n\
         def main(), do: swap(3, fn x -> x end, fn y -> y + 1 end).(1)\n",
    );
    observed
        .compiler
        .compile_root_jit(root)
        .expect("a capture cycle settles");
    let edges = interface_edges(&observed.runs());
    assert!(
        edges.iter().any(|(a, b)| a != b && edges.contains(&(*b, *a))),
        "two interfaces read one another: {edges:?}"
    );
}

/// `walk` returns what `each` returns, and `each` is handed a closure that
/// calls `walk` back. To lay out its own callable input `each` reads the
/// closure's captures, while the closure's return still waits on the recursion
/// `each` belongs to. Inputs are laid out without a return, so that read is
/// answered and the recursion settles.
const WALK_THROUGH_A_HANDED_ON_CLOSURE: &str = "def nest(0), do: 1\n\
     def nest(n), do: [nest(n - 1), n]\n\
     def each(_f, []), do: []\n\
     def each(f, [h | t]), do: [f.(h) | each(f, t)]\n\
     def walk(list, fun) when is_list(list), do: each(fn x -> walk(fun.(x), fun) end, list)\n\
     def walk(x, _fun), do: x\n\
     def main(), do: walk(nest(2), fn x -> x end)\n";

#[test]
fn a_recursion_that_returns_through_a_closure_it_hands_on_settles() {
    use crate::compiler2::identity::ModuleId;
    let (mut observed, root) = Observed::new(WALK_THROUGH_A_HANDED_ON_CLOSURE);
    observed
        .compiler
        .compile_root_jit(root)
        .expect("the recursion's returns wait on each other only along return edges");

    let each = observed
        .compiler
        .world_mut()
        .reference_function(ModuleId::GLOBAL, "each", 2);
    let input_runs = last_runs(&observed.runs(), |job| {
        matches!(job, Job::DeriveTransportLayout(_, TransportLayoutPart::Inputs))
    });
    let reads_foreign_captures = |run: &Run| {
        run.reads
            .iter()
            .any(|fact| matches!(fact, FactKey::TransportInputs(read) if read.activation.function != each))
    };
    assert!(
        input_runs
            .iter()
            .filter(|run| transport_job_owner(&run.job).is_some_and(|owner| owner.activation.function == each))
            .any(reads_foreign_captures),
        "`each` lays out its callable input from the capture inputs of the closure it is handed"
    );
    for run in &input_runs {
        let returns: Vec<_> = run
            .reads
            .iter()
            .filter(|fact| matches!(fact, FactKey::TransportReturn(_)))
            .collect();
        assert!(
            returns.is_empty(),
            "{:?} lays out an input from a return: {returns:?}",
            run.job
        );
    }
}

/// An executable with no inputs has no input layouts to publish, so nothing
/// asks for its inputs fact and no job derives it.
#[test]
fn an_executable_without_inputs_runs_no_inputs_job() {
    let (mut observed, root) = Observed::new("def main(), do: 1\n");
    let main = observed.compiler.root_function(root);
    observed.compiler.compile_root_jit(root).expect("compiles");
    let main_jobs: Vec<Job> = last_runs(&observed.runs(), |job| {
        transport_job_owner(job).is_some_and(|owner| owner.activation.function == main)
    })
    .into_iter()
    .map(|run| run.job)
    .collect();
    assert!(
        main_jobs
            .iter()
            .any(|job| matches!(job, Job::DeriveTransportLayout(_, TransportLayoutPart::Return)))
            && main_jobs
                .iter()
                .any(|job| matches!(job, Job::DeriveTransportLayout(_, TransportLayoutPart::Body))),
        "main lays out its return and its body: {main_jobs:?}"
    );
    assert!(
        !main_jobs
            .iter()
            .any(|job| matches!(job, Job::DeriveTransportLayout(_, TransportLayoutPart::Inputs))),
        "main has no inputs, so no job lays them out: {main_jobs:?}"
    );
}

/// A layout job waits behind its gates only for facts it goes on to read: a
/// gate it never reads would order the job after work it does not stand on.
/// Here no body reads its own return, so no body is woken by it.
#[test]
fn a_layout_job_is_woken_only_by_facts_it_reads() {
    use crate::compiler2::drive::DependencyKey;
    let (mut observed, root) = Observed::new(
        "def a(x), do: x + 1\ndef b(x), do: {x, x}\ndef main() do\n  x = a(1)\n  y = b(2)\n  {x, y, x, y}\nend\n",
    );
    let wakes: Rc<RefCell<Vec<(Job, FactKey)>>> = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&wakes);
    observed
        .compiler
        .telemetry()
        .attach_raw_span2_0::<Job, crate::compiler2::JobStartCause, _, _, _>(
            &["fz", "compiler2", "job"],
            move |_, _, _, job, cause| {
                if let (Some(_), Some(use_)) = (transport_job_owner(job), cause.woken_by())
                    && let DependencyKey::Fact(fact) = use_.fact()
                {
                    sink.borrow_mut().push((job.clone(), fact.clone()));
                }
            },
            |_, _, _, _| {},
            |_, _, _, _| {},
        );
    observed.compiler.compile_root_jit(root).expect("compiles");
    let runs = observed.runs();
    let wakes = wakes.borrow();
    assert!(!wakes.is_empty(), "layout jobs wait behind their gates");
    for (job, fact) in wakes.iter() {
        assert!(
            runs.iter().any(|run| &run.job == job && run.reads.contains(fact)),
            "{job:?} was woken by {fact:?}, which it never reads"
        );
    }
}

/// The shape of a layout with every world-local id erased: what two worlds
/// that made the same decision agree on.
fn layout_skeleton(world: &World, layout: crate::compiler2::pull::TransportLayout) -> String {
    use crate::compiler2::transport::{ShapeDescr, TransportCarrier};
    let shape = match world.shape(layout.structural) {
        ShapeDescr::Nothing => "nothing".to_string(),
        ShapeDescr::Lane(lane) => format!("lane:{:?}", world.lane(*lane).class),
        ShapeDescr::Tuple(fields) => {
            let fields: Vec<_> = fields.iter().map(|field| layout_skeleton(world, *field)).collect();
            format!("tuple({})", fields.join(","))
        }
        ShapeDescr::Callable(callable) => {
            let captures: Vec<_> = world
                .callable(*callable)
                .capture_layouts
                .iter()
                .map(|capture| layout_skeleton(world, *capture))
                .collect();
            format!("callable({})", captures.join(","))
        }
        ShapeDescr::Cursor { .. } => "cursor".to_string(),
        ShapeDescr::Union { fields, .. } => {
            let fields: Vec<_> = fields.iter().map(|field| layout_skeleton(world, *field)).collect();
            format!("union({})", fields.join(","))
        }
    };
    match layout.carrier {
        TransportCarrier::Absent => shape,
        TransportCarrier::ValueRef(_) => format!("{shape}@ref"),
    }
}

/// Every interface a run settled, by function name and position kind.
fn interface_skeletons(observed: &mut Observed, named: &[(&str, usize)]) -> Vec<String> {
    use crate::compiler2::identity::ModuleId;
    let functions: Vec<_> = named
        .iter()
        .map(|(name, arity)| {
            (
                observed
                    .compiler
                    .world_mut()
                    .reference_function(ModuleId::GLOBAL, *name, *arity),
                *name,
                *arity,
            )
        })
        .collect();
    let world = observed.compiler.world();
    let mut lines = Vec::new();
    for run in last_runs(&observed.runs(), |job| {
        matches!(job, Job::DeriveTransportLayout(_, TransportLayoutPart::Return))
    }) {
        let Job::DeriveTransportLayout(executable, TransportLayoutPart::Return) = &run.job else {
            continue;
        };
        let Some((_, name, arity)) = functions
            .iter()
            .find(|(function, _, _)| *function == executable.activation.function)
        else {
            continue;
        };
        let inputs = world.transport_inputs(executable);
        assert_eq!(
            inputs.is_some(),
            *arity > 0,
            "{name}/{arity} has an inputs fact exactly when it has inputs"
        );
        let returned = world.transport_return(executable).expect("a run return is settled");
        let mut per_position: Vec<String> = inputs
            .into_iter()
            .flat_map(|inputs| inputs.iter())
            .chain(returned.iter())
            .map(|(position, layout)| {
                let kind = match position {
                    crate::compiler2::transport::TransportPosition::ExecutableInput { semantic_index, .. } => {
                        format!("in{semantic_index}")
                    }
                    crate::compiler2::transport::TransportPosition::ExecutableReturn { .. } => "ret".to_string(),
                    other => format!("{other:?}"),
                };
                format!("{kind}={}", layout_skeleton(world, layout))
            })
            .collect();
        per_position.sort();
        lines.push(format!("{name}: {}", per_position.join(" ")));
    }
    lines.sort();
    lines
}

/// The interface layouts do not depend on the order the work is discovered
/// in: the same functions defined in the opposite order, so the jobs run in
/// the opposite order, settle the same layouts.
#[test]
fn interfaces_settle_the_same_layouts_whatever_order_the_work_is_discovered_in() {
    let functions = [
        "def even(n), do: if n == 0, do: true, else: odd(n - 1)\n",
        "def odd(n), do: if n == 0, do: false, else: even(n - 1)\n",
        "def swap(0, a, _b), do: a\ndef swap(n, a, b), do: swap(n - 1, fn x -> b.(x) end, fn y -> a.(y) end)\n",
        "def pair(x), do: {x, fn y -> x + y end}\n",
    ];
    let main = "def main(), do: {even(4), swap(3, fn x -> x end, fn y -> y + 1 end).(1), pair(2)}\n";
    let mut forward = functions.join("");
    forward.push_str(main);
    let mut reversed = functions.iter().rev().copied().collect::<String>();
    reversed.push_str(main);

    let skeletons = |text: &str| {
        let (mut observed, root) = Observed::new(text);
        observed.compiler.compile_root_jit(root).expect("compiles");
        interface_skeletons(
            &mut observed,
            &[("even", 1), ("odd", 1), ("swap", 3), ("pair", 1), ("main", 0)],
        )
    };
    let (forward, reversed) = (skeletons(&forward), skeletons(&reversed));
    assert!(
        forward.len() >= 5,
        "the program has interfaces to compare: {forward:#?}"
    );
    assert_eq!(forward, reversed);
}

/// Two recursive functions that share a callee: whichever of them the typed
/// origin order names cuts its edge to the other, and the shared function's
/// interface is read by both.
#[test]
fn recursive_executables_sharing_a_function_cut_one_edge_and_settle() {
    use crate::compiler2::FunctionId;
    use crate::compiler2::identity::ModuleId;
    let (mut observed, root) = Observed::new(
        "def twice(x), do: {x, x}\n\
         def even(n), do: if n == 0, do: twice(true), else: odd(n - 1)\n\
         def odd(n), do: if n == 0, do: twice(false), else: even(n - 1)\n\
         def main() do\n  e = even(4)\n  o = odd(3)\n  {e, o, e, o}\nend\n",
    );
    observed.compiler.compile_root_jit(root).expect("compiles");
    let edges = interface_edges(&observed.runs());
    let world = observed.compiler.world_mut();
    let mut function = |name: &str| world.reference_function(ModuleId::GLOBAL, name, 1);
    let (twice, even, odd) = (function("twice"), function("even"), function("odd"));
    let reading = |callee: FunctionId| {
        edges
            .iter()
            .filter(|(_, read)| *read == callee)
            .map(|(owner, _)| *owner)
            .collect::<std::collections::BTreeSet<_>>()
            .len()
    };
    assert_eq!(
        reading(twice),
        2,
        "both recursive functions read the shared function's interface"
    );
    let (even, odd) = (reading(even), reading(odd));
    assert_eq!(
        even + odd,
        3,
        "main reads each of the pair, and exactly one of them reads the other besides: {edges:?}"
    );
}

#[test]
fn only_the_body_whose_direct_edge_can_be_cut_subscribes_to_reach() {
    for (callee, needs_reach) in [("zz", false), ("aa", true)] {
        let (mut observed, root) = Observed::new(&format!("def main(), do: {callee}(3)\ndef {callee}(n), do: n\n"));
        assert_eq!(observed.compiler.run_root_interp(root), Ok(3));
        let owner = observed.compiler.root_function(root);
        let runs = observed.runs();
        let bodies = last_runs(
            &runs,
            |job| matches!(job, Job::DeriveTransportLayout(key, TransportLayoutPart::Body) if key.activation.function == owner),
        );
        assert!(!bodies.is_empty(), "the caller's body was evaluated");
        for run in bodies {
            assert_eq!(
                run.reads.iter().any(|fact| matches!(fact, FactKey::ExecutableReach(_))),
                needs_reach,
                "main calls {callee}: only an answer that can cut this body edge is a dependency"
            );
        }
    }
}

/// A function builds a tuple after a call that took one of the tuple's values
/// as its argument, and its one caller reads the other two fields. The value
/// has a lane of its own, as the call's argument, but nothing keeps it for the
/// construction after the call, so the returned tuple carries no lane for it.
#[test]
fn a_built_tuple_has_no_lane_for_a_field_its_reader_ignores() {
    let text = "def mk(cps), do: [length(cps)]\n\
                def compile({sep, cps, :undefined}), do: {sep, cps, mk(cps)}\n\
                def outer(bin, {sep, _, pat}), do: {bin, sep, pat}\n\
                def main(), do: outer(\"x\", compile({[1], [2, 3], :undefined}))\n";
    let (mut observed, root) = Observed::new(text);
    observed.compiler.compile_root_jit(root).expect("compiles");
    assert_eq!(
        interface_skeletons(&mut observed, &[("compile", 1)]),
        ["compile: in0=tuple(lane:Value,lane:Value,nothing) ret=tuple(lane:Value,nothing,lane:Value)"]
    );
}
