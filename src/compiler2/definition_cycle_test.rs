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

/// The wait-for graph of `waits` over what `world`'s work graph holds.
fn graph_of(
    world: &World,
    waits: &[UnresolvedWait<Job, DependencyKey>],
    deferred: impl Fn(&ProductScope) -> Vec<FactUse<FactKey>>,
) -> WaitForGraph {
    WaitForGraph::new(
        waits,
        &world.work_graph,
        &NoExternalDependencyStates,
        world.types(),
        producer,
        deferred,
    )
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
        graph_of(&World::new(), &waits, deferred).definition_cycle(),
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
    assert_eq!(graph_of(&World::new(), &waits, deferred).definition_cycle(), None);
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
        graph_of(&world, &waits, deferred).definition_cycle(),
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

    assert_eq!(graph_of(&world, &waits, |_| Vec::new()).definition_cycle(), None);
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
    assert_eq!(graph_of(&world, &waits, |_| Vec::new()).definition_cycle(), None);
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
        graph_of(&world, &waits, |_| Vec::new()).definition_cycle(),
        Some(DefinitionCycle {
            module: m,
            entry: Job::CheckDeclarations(declared),
            exit: DependencyKey::Fact(FactKey::DeclarationsChecked(declared)),
            stalled_by_it: HashSet::from_iter([Job::DefineModule(m), Job::CheckDeclarations(declared)]),
        })
    );
}
