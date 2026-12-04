use super::{DefinitionCycle, WaitForGraph};
use crate::compiler2::SourceOwner;
use crate::compiler2::drive::{DependencyKey, FactKey, Job, JobEffects, ProductAddress};
use crate::compiler2::identity::{FunctionId, ModuleId, RootId};
use crate::compiler2::pull::{ProductKey, ProductScope};
use crate::compiler2::world::World;
use crate::fast_hash::HashSet;
use fz_engine::{FactUse, NoExternalDependencyStates, UnresolvedWait};

fn module(raw: u32) -> ModuleId {
    ModuleId::for_test(raw)
}

fn function(raw: u32) -> FunctionId {
    FunctionId::from_coordinate(raw)
}

fn macro_program(root: u32) -> ProductAddress {
    let root = RootId::for_test(root);
    ProductAddress::of(ProductKey::RootBackendProduct(root), root)
}

fn wait(dependency: DependencyKey, jobs: &[Job]) -> UnresolvedWait<Job, DependencyKey> {
    UnresolvedWait {
        fact: FactUse::current(dependency),
        jobs: jobs.to_vec(),
    }
}

fn fact_wait(fact: FactKey, jobs: &[Job]) -> UnresolvedWait<Job, DependencyKey> {
    wait(DependencyKey::Fact(fact), jobs)
}

fn producer(fact: &FactKey) -> Option<Job> {
    match fact {
        FactKey::ModuleDefined(module) => Some(Job::DefineModule(*module)),
        FactKey::StructDefined(module) => Some(Job::DefineModule(*module)),
        FactKey::LoweredBody(function) => Some(Job::LowerFunction(*function)),
        FactKey::CodeIndexed(code) => Some(Job::IndexCode(*code)),
        _ => None,
    }
}

/// The definition cycle of `waits` over what `world`'s work graph holds.
fn cycle_of(
    world: &World,
    waits: &[UnresolvedWait<Job, DependencyKey>],
    deferred: impl Fn(&ProductScope) -> Vec<FactUse<FactKey>>,
) -> Option<DefinitionCycle> {
    WaitForGraph::new(
        waits,
        &world.work_graph,
        &NoExternalDependencyStates,
        producer,
        deferred,
    )
    .definition_cycle(world.types())
}

/// `M`'s definition waits on a macro's compiled program; that program's drive
/// deferred on the lowered body of `g`; lowering `g` waits on `M`'s definition.
/// `main` lowers only once `M` is defined, so it is stalled by the loop too.
#[test]
fn a_definition_that_waits_through_a_macro_program_on_itself_is_a_cycle() {
    let (m, g, main) = (module(7), function(1), function(2));
    let waits = [
        wait(DependencyKey::Product(macro_program(5)), &[Job::DefineModule(m)]),
        fact_wait(
            FactKey::ModuleDefined(m),
            &[Job::LowerFunction(g), Job::LowerFunction(main)],
        ),
    ];
    let deferred = |scope: &ProductScope| match scope {
        ProductScope::Root(_) => vec![FactUse::current(FactKey::LoweredBody(g))],
        ProductScope::Program => Vec::new(),
    };
    assert_eq!(
        cycle_of(&World::new(), &waits, deferred),
        Some(DefinitionCycle {
            module: m,
            entry: Job::LowerFunction(g),
            exit: DependencyKey::Product(macro_program(5)),
            stalled_by_it: HashSet::from_iter([Job::DefineModule(m), Job::LowerFunction(g), Job::LowerFunction(main)]),
        })
    );
}

/// `M`'s definition waits on a macro's program that waits on a module nothing
/// defines. `M` is stalled, and `main` waits on `M`, but nothing leads back to
/// `M`'s definition: the fault is the other module, not a loop.
#[test]
fn a_stalled_definition_that_waits_on_something_else_is_no_cycle() {
    let (m, nope, main) = (module(7), module(8), function(2));
    let waits = [
        wait(DependencyKey::Product(macro_program(5)), &[Job::DefineModule(m)]),
        fact_wait(FactKey::ModuleDefined(m), &[Job::LowerFunction(main)]),
    ];
    let deferred = |_: &ProductScope| vec![FactUse::current(FactKey::ModuleDefined(nope))];
    assert_eq!(cycle_of(&World::new(), &waits, deferred), None);
}

/// `M`'s definition holds `StructDefined(M)` while it waits, settled, on a
/// macro's compiled program. That program's drive wants the settled lowered
/// body of `g`. `g`'s lowering FINISHED, so no job is parked on it, but it read
/// `StructDefined(M)`, which can still move: `g`'s body is unfinal, and it is
/// unfinal only because of that read. The wait is a loop through a finished job.
#[test]
fn a_definition_whose_settled_wait_is_held_back_by_a_finished_job_reading_the_definition_is_a_cycle() {
    let (m, g) = (module(7), function(1));
    let mut world = World::new();
    world.complete_job(
        Job::DefineModule(m),
        JobEffects {
            outputs: vec![FactKey::StructDefined(m)],
            product_waits: vec![macro_program(5)],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::LowerFunction(g),
        JobEffects {
            reads: vec![FactUse::current(FactKey::StructDefined(m))],
            outputs: vec![FactKey::LoweredBody(g)],
            ..JobEffects::default()
        },
    );
    assert!(
        !world.fact_is_settled(&FactKey::LoweredBody(g)),
        "the finished lowering is unfinal because it read a fact that can still move"
    );
    let waits = world.unresolved_waits();
    assert_eq!(
        waits.len(),
        1,
        "only the definition is parked: nothing waits on the body"
    );
    let deferred = |_: &ProductScope| vec![FactUse::settled(FactKey::LoweredBody(g))];

    assert_eq!(
        cycle_of(&world, &waits, deferred),
        Some(DefinitionCycle {
            module: m,
            entry: Job::LowerFunction(g),
            exit: DependencyKey::Product(macro_program(5)),
            stalled_by_it: HashSet::from_iter([Job::DefineModule(m), Job::LowerFunction(g)]),
        })
    );
}

/// `M`'s definition and `g`'s lowering read each other's answers at `Current`:
/// an ordinary fixpoint, whatever holds it up. `main` waits settled on `g`'s
/// body, and `M`'s definition waits on a fact nothing publishes. No wait of
/// `M`'s definition is `Settled` or `Concluded`, so no definition loop is
/// reported, and `main` is not stalled by one.
#[test]
fn a_ring_of_current_reads_is_not_a_definition_cycle() {
    let (m, g, main, missing) = (module(7), function(1), function(2), module(8));
    let mut world = World::new();
    world.complete_job(
        Job::DefineModule(m),
        JobEffects {
            reads: vec![FactUse::current(FactKey::LoweredBody(g))],
            waits: vec![FactUse::current(FactKey::ModuleDefined(missing))],
            outputs: vec![FactKey::StructDefined(m)],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::LowerFunction(g),
        JobEffects {
            reads: vec![FactUse::current(FactKey::StructDefined(m))],
            outputs: vec![FactKey::LoweredBody(g)],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::LowerFunction(main),
        JobEffects {
            waits: vec![FactUse::settled(FactKey::LoweredBody(g))],
            ..JobEffects::default()
        },
    );
    let waits = world.unresolved_waits();
    assert_eq!(waits.len(), 2, "the definition and `main` are parked");

    assert_eq!(cycle_of(&world, &waits, |_| Vec::new()), None);
}

/// `M`'s definition waits, at `Current`, on an index nobody has published. The
/// indexing that would produce it ran, read `StructDefined(M)` (which can still
/// move), and published nothing. A `Current` wait is met by presence alone, so
/// what that indexing read is no reason for the wait: the stall is a missing
/// index, not a loop through the definition.
#[test]
fn a_current_wait_is_not_led_back_to_the_definition_by_the_reads_of_a_finished_job() {
    let (m, code) = (module(7), SourceOwner::for_test(1));
    let mut world = World::new();
    world.complete_job(
        Job::DefineModule(m),
        JobEffects {
            waits: vec![FactUse::current(FactKey::CodeIndexed(code))],
            outputs: vec![FactKey::StructDefined(m)],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        Job::IndexCode(code),
        JobEffects {
            reads: vec![FactUse::current(FactKey::StructDefined(m))],
            ..JobEffects::default()
        },
    );
    let waits = world.unresolved_waits();
    assert_eq!(cycle_of(&world, &waits, |_| Vec::new()), None);
}

/// `M`'s definition waits, `Concluded`, on the declarations of a source unit.
/// That unit's check and the indexing it waits on climb together: one open
/// group. The check has answered, and no publisher of the declarations is queued
/// to re-run, yet the answer is withheld from the definition, which is outside
/// the group, until the group closes. The check read `StructDefined(M)`, which
/// can still move. Nothing is dirty and nothing waits on the check: only the
/// group says why the definition waits, and what the group is waiting on is the
/// definition.
#[test]
fn a_concluded_wait_withheld_by_an_open_group_that_reads_the_definition_is_a_cycle() {
    let (m, missing) = (module(7), module(8));
    let (declared, indexed) = (SourceOwner::for_test(1), SourceOwner::for_test(2));
    let (check, index) = (Job::CheckDeclarations(declared), Job::IndexCode(indexed));
    let mut world = World::new();
    world.complete_job(
        Job::DefineModule(m),
        JobEffects {
            waits: vec![FactUse::concluded(FactKey::DeclarationsChecked(declared))],
            outputs: vec![FactKey::StructDefined(m)],
            ..JobEffects::default()
        },
    );
    world.complete_job(
        check.clone(),
        JobEffects::wait_on_current(FactKey::CodeIndexed(indexed)),
    );
    world.complete_job(
        index.clone(),
        JobEffects::wait_on_current(FactKey::ModuleDefined(missing)),
    );
    let mut joins = fz_engine::PartnerJoins::default();
    assert!(
        world.work_graph.partnership(&check, &index, &mut joins),
        "the check waits on the indexing"
    );
    world.work_graph.join_partners(joins);
    world.complete_job(
        check,
        JobEffects {
            reads: vec![FactUse::current(FactKey::StructDefined(m))],
            outputs: vec![FactKey::DeclarationsChecked(declared)],
            ..JobEffects::default()
        },
    );
    assert!(
        world
            .work_graph
            .facts()
            .is_locally_settled(&DependencyKey::Fact(FactKey::DeclarationsChecked(declared))),
        "no publisher of the declarations is queued to re-run"
    );
    let waits = world.unresolved_waits();
    assert_eq!(
        waits.len(),
        2,
        "the definition and the indexing are parked; the check answered"
    );

    assert_eq!(
        cycle_of(&world, &waits, |_| Vec::new()),
        Some(DefinitionCycle {
            module: m,
            entry: Job::CheckDeclarations(declared),
            exit: DependencyKey::Fact(FactKey::DeclarationsChecked(declared)),
            stalled_by_it: HashSet::from_iter([Job::DefineModule(m), Job::CheckDeclarations(declared)]),
        })
    );
}

/// `M`'s definition waits, settled, through each of `programs` (macro programs)
/// on the settled lowered body of every function in `lowerings`. Each lowering
/// FINISHED having read `StructDefined(M)`, which can still move, so each body
/// is unfinal only because of the definition. The jobs are registered in the
/// order the arguments give, which is the order the work graph stores them in.
fn definition_held_by_finished_lowerings(
    programs: &[u32],
    lowerings: &[u32],
) -> (World, Vec<UnresolvedWait<Job, DependencyKey>>) {
    let mut world = World::new();
    register_held_definition(&mut world, module(7), programs, lowerings);
    let waits = world.unresolved_waits();
    (world, waits)
}

fn register_held_definition(world: &mut World, m: ModuleId, programs: &[u32], lowerings: &[u32]) {
    world.complete_job(
        Job::DefineModule(m),
        JobEffects {
            outputs: vec![FactKey::StructDefined(m)],
            product_waits: programs.iter().map(|root| macro_program(*root)).collect(),
            ..JobEffects::default()
        },
    );
    for lowering in lowerings {
        world.complete_job(
            Job::LowerFunction(function(*lowering)),
            JobEffects {
                reads: vec![FactUse::current(FactKey::StructDefined(m))],
                outputs: vec![FactKey::LoweredBody(function(*lowering))],
                ..JobEffects::default()
            },
        );
    }
}

fn settled_bodies_of(lowerings: &[u32]) -> impl Fn(&ProductScope) -> Vec<FactUse<FactKey>> + use<'_> {
    move |_| {
        lowerings
            .iter()
            .map(|lowering| FactUse::settled(FactKey::LoweredBody(function(*lowering))))
            .collect()
    }
}

fn every_order<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
    match items {
        [] => vec![Vec::new()],
        _ => (0..items.len())
            .flat_map(|at| {
                let mut rest = items.to_vec();
                let first = rest.remove(at);
                every_order(&rest).into_iter().map(move |mut tail| {
                    tail.insert(0, first.clone());
                    tail
                })
            })
            .collect(),
    }
}

/// Three finished lowerings hold the definition's wait back, and two macro
/// programs lead to them. Whatever order the jobs were registered in, and
/// whatever order the waits and the deferred questions are listed in, the
/// report names the same entry and the same exit.
#[test]
fn the_reported_entry_and_exit_do_not_depend_on_the_order_things_are_registered_in() {
    let expected = |stalled: &[u32]| DefinitionCycle {
        module: module(7),
        entry: Job::LowerFunction(function(1)),
        exit: DependencyKey::Product(macro_program(5)),
        stalled_by_it: HashSet::from_iter(
            std::iter::once(Job::DefineModule(module(7)))
                .chain(stalled.iter().map(|lowering| Job::LowerFunction(function(*lowering)))),
        ),
    };
    for lowerings in every_order(&[1, 2, 3]) {
        for programs in every_order(&[5, 6]) {
            let (world, waits) = definition_held_by_finished_lowerings(&programs, &lowerings);
            for questions in every_order(&[1, 2, 3]) {
                assert_eq!(
                    cycle_of(&world, &waits, settled_bodies_of(&questions)),
                    Some(expected(&[1, 2, 3])),
                    "lowerings {lowerings:?}, programs {programs:?}, questions {questions:?}"
                );
            }
        }
    }
}

/// Two finished lowerings are both in the nearest layer and both wait on the
/// definition's fact: the report names the least of them, not the one
/// registered first.
#[test]
fn of_two_entries_in_the_nearest_layer_the_least_is_reported() {
    for lowerings in [[2, 1], [1, 2]] {
        let (world, waits) = definition_held_by_finished_lowerings(&[5], &lowerings);
        let cycle = cycle_of(&world, &waits, settled_bodies_of(&[2, 1])).expect("a cycle");
        assert_eq!(
            cycle.entry,
            Job::LowerFunction(function(1)),
            "registered as {lowerings:?}"
        );
    }
}

/// Two of the definition's waits lead to the one entry: the exit is the least
/// of them, not the one listed first.
#[test]
fn of_two_waits_leading_to_the_entry_the_least_is_the_exit() {
    for programs in [[6, 5], [5, 6]] {
        let (world, waits) = definition_held_by_finished_lowerings(&programs, &[1]);
        let cycle = cycle_of(&world, &waits, settled_bodies_of(&[1])).expect("a cycle");
        assert_eq!(
            cycle.exit,
            DependencyKey::Product(macro_program(5)),
            "waits listed as {programs:?}"
        );
    }
}

/// Two definitions each close a loop through a finished lowering. The one
/// reported is the first stalled definition in the frontier's order, which the
/// work graph's own ordering fixes, whatever order the jobs were registered in.
#[test]
fn of_two_looping_definitions_the_first_in_the_frontier_is_reported() {
    let (first, second) = (module(7), module(8));
    for registered in every_order(&[(first, 5, 1), (second, 6, 2)]) {
        let mut world = World::new();
        for (m, program, lowering) in &registered {
            register_held_definition(&mut world, *m, &[*program], &[*lowering]);
        }
        let waits = world.unresolved_waits();
        let deferred = |scope: &ProductScope| match scope {
            ProductScope::Root(root) if *root == RootId::for_test(5) => settled_bodies_of(&[1])(scope),
            ProductScope::Root(_) => settled_bodies_of(&[2])(scope),
            ProductScope::Program => Vec::new(),
        };
        let cycle = cycle_of(&world, &waits, deferred).expect("a cycle");
        assert_eq!(cycle.module, first, "registered as {registered:?}");
        assert_eq!(cycle.entry, Job::LowerFunction(function(1)));
    }
}

/// A definition that waits on a fact it produces itself is its own entry, and
/// that wait is the exit.
#[test]
fn a_definition_waiting_on_a_fact_it_produces_is_its_own_entry() {
    let m = module(7);
    let waits = [fact_wait(FactKey::ModuleDefined(m), &[Job::DefineModule(m)])];
    assert_eq!(
        cycle_of(&World::new(), &waits, |_| Vec::new()),
        Some(DefinitionCycle {
            module: m,
            entry: Job::DefineModule(m),
            exit: DependencyKey::Fact(FactKey::ModuleDefined(m)),
            stalled_by_it: HashSet::from_iter([Job::DefineModule(m)]),
        })
    );
}
