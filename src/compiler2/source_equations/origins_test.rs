use super::*;
use crate::compiler2::ExecutableNeed;
use crate::compiler2::drive::JobEffects;
use fz_engine::FactUse;

impl Relations {
    pub(in crate::compiler2) fn has_stack_family(&self, function: FunctionId) -> bool {
        self.published.contains_key(&function)
    }
}

#[test]
fn an_omitted_root_seed_withdraws_its_stack_origin() {
    for (recursive_echo, rebase) in [(false, false), (true, false), (false, true), (true, true)] {
        verify_seed_withdrawal(recursive_echo, rebase);
    }
}

fn verify_seed_withdrawal(recursive_echo: bool, rebase: bool) {
    let mut world = World::new();
    let root = world.submit_root(None, "scan".to_owned(), 1, ExecutableNeed::Value);
    let function = world.root_function(root);
    let empty = world.types_mut().empty_list();
    let key = ActivationKey::from_inputs(root, function, &[empty], world.types_mut());
    let cycle = Rc::new(Cycle {
        positions: BTreeMap::from([(function, ArgumentSlot(0))]),
        consumers: BTreeSet::from([function]),
        preserved: BTreeSet::new(),
    });
    let publisher = Job::SeedRoot(root);
    let ground = FactKey::StaticReach(function);
    let publish_ground = |world: &mut World| {
        world.complete_job(
            Job::DeriveStaticReach(function),
            JobEffects {
                outputs: vec![ground.clone()],
                changed: vec![ground.clone()],
                ..JobEffects::default()
            },
        );
    };
    let feed = || vec![(key.clone(), vec![empty].into())];
    let seed = || JobEffects {
        reads: vec![FactUse::current(ground.clone())],
        activation_input_contributions: feed(),
        ..JobEffects::default()
    };
    let reader = Job::LowerFunction(function);
    let read = |world: &mut World, uses: &mut UseCollector| {
        world
            .source_relations
            .seeds(&world.activation_inputs, &key, &cycle, uses, |fact| {
                world
                    .work_graph
                    .facts()
                    .revision(&DependencyKey::Fact(fact.clone()))
                    .is_some()
            })
    };

    publish_ground(&mut world);
    world.complete_job(publisher.clone(), seed());
    if recursive_echo {
        world.complete_job(
            Job::AnalyzeActivation(key.clone()),
            JobEffects {
                activation_input_contributions: feed(),
                ..JobEffects::default()
            },
        );
    }
    let mut uses = UseCollector::new(reader.clone());
    assert_eq!(read(&mut world, &mut uses), vec![(key.clone(), vec![empty])]);
    if rebase {
        // Republishing after the first observation establishes the origin
        // fact itself. The other cases observe only its bootstrap claim.
        world.complete_job(publisher.clone(), seed());
    }
    assert_eq!(world.has_fact(&FactKey::StackOrigins(key.clone())), rebase);
    let mut uses = UseCollector::new(reader.clone());
    read(&mut world, &mut uses);
    let (reads, waits) = uses.into_reads_waits();
    assert!(waits.is_empty());
    world.complete_job(
        reader.clone(),
        JobEffects {
            reads,
            ..JobEffects::default()
        },
    );
    if rebase {
        publish_ground(&mut world);
        assert!(world.work_graph.rebased(&publisher));
    }
    while world.work_graph.pop().is_some() {}

    let step = world.complete_job(publisher.clone(), JobEffects::default());
    assert_eq!(world.activation_inputs_joined(&key).is_some(), recursive_echo);
    assert_eq!(world.source_relations.origins.contains_key(&key), recursive_echo);
    let mut uses = UseCollector::new(reader.clone());
    assert!(
        read(&mut world, &mut uses).is_empty(),
        "the withdrawn seed is no longer an origin"
    );
    assert!(step.wakes.iter().any(|wake| wake.job == reader && wake.shift));

    world.complete_job(publisher, seed());
    assert_eq!(read(&mut world, &mut uses), vec![(key.clone(), vec![empty])]);
}

#[test]
fn seed_watches_track_external_entry_activations_across_internal_origin_changes() {
    use crate::compiler2::map_base::MapReach;
    use crate::compiler2::semantic::{ActivationInputAlternatives, ActivationInputRow};
    use crate::fast_hash::{HashMap, HashSet};

    let mut world = World::new();
    let root = world.submit_root(None, "scan".to_owned(), 1, ExecutableNeed::Value);
    let function = world.root_function(root);
    let empty = world.types_mut().empty_list();
    let keys = ["target", "left", "right", "root", "unrelated"].map(|name| {
        let ty = world.types_mut().atom_lit(name);
        ActivationKey::from_inputs(root, function, &[ty], world.types_mut())
    });
    let [target, left, right, entry, unrelated] = &keys;
    let cycle = Rc::new(Cycle {
        positions: BTreeMap::from([(function, ArgumentSlot(0))]),
        consumers: BTreeSet::from([function]),
        preserved: BTreeSet::new(),
    });
    let observer = Job::AnalyzeActivation(target.clone());
    let mut inputs = ActivationInputMap::new();
    let mark = |world: &mut World,
                inputs: &mut ActivationInputMap<Job>,
                publisher,
                before: &[&ActivationKey],
                after: &[&ActivationKey],
                ty| {
        let next = after
            .iter()
            .map(|&key| {
                let reach = MapReach::NONE;
                let row = ActivationInputRow::new(vec![ty], vec![reach]);
                (key.clone(), ActivationInputAlternatives::from_row(row))
            })
            .collect::<HashMap<_, _>>();
        inputs.conclude_exact(
            world.types_mut(),
            publisher,
            before.iter().map(|&key| key.clone()).collect::<HashSet<_>>(),
            next,
        );
    };
    let read = |world: &mut World, inputs: &ActivationInputMap<Job>| {
        let mut uses = UseCollector::new(observer.clone());
        world
            .source_relations
            .seeds(inputs, target, &cycle, &mut uses, |_| true)
    };

    let seed = Job::SeedRoot(root);
    let unrelated_seed = Job::SeedActivation(unrelated.clone());
    let distinct = world.types_mut().atom_lit("distinct");
    mark(&mut world, &mut inputs, seed.clone(), &[], &[entry], empty);
    mark(
        &mut world,
        &mut inputs,
        unrelated_seed.clone(),
        &[],
        &[unrelated],
        distinct,
    );
    mark(
        &mut world,
        &mut inputs,
        Job::AnalyzeActivation(entry.clone()),
        &[],
        &[left, right],
        empty,
    );
    mark(
        &mut world,
        &mut inputs,
        Job::AnalyzeActivation(left.clone()),
        &[],
        &[target],
        empty,
    );
    assert_eq!(read(&mut world, &inputs), vec![(entry.clone(), vec![empty])]);

    mark(
        &mut world,
        &mut inputs,
        Job::AnalyzeActivation(left.clone()),
        &[target],
        &[],
        empty,
    );
    mark(
        &mut world,
        &mut inputs,
        Job::AnalyzeActivation(right.clone()),
        &[],
        &[target],
        empty,
    );
    assert!(
        world
            .source_relations
            .refresh_seed_watches(&inputs, [target], empty)
            .is_empty()
    );
    assert_eq!(read(&mut world, &inputs), vec![(entry.clone(), vec![empty])]);

    // The same seed row now enters at a different activation of scan/1.
    // Route consumers must be able to abandon the old root's transfers.
    mark(&mut world, &mut inputs, seed.clone(), &[entry], &[right], empty);
    assert_eq!(
        world
            .source_relations
            .refresh_seed_watches(&inputs, [entry, right], empty),
        vec![target.clone()],
        "a different entry activation changes routing even with identical seed columns"
    );
    assert_eq!(read(&mut world, &inputs), vec![(right.clone(), vec![empty])]);
    mark(&mut world, &mut inputs, seed.clone(), &[right], &[entry], empty);
    assert_eq!(
        world
            .source_relations
            .refresh_seed_watches(&inputs, [entry, right], empty),
        vec![target.clone()]
    );

    mark(&mut world, &mut inputs, seed, &[entry], &[], empty);
    mark(
        &mut world,
        &mut inputs,
        unrelated_seed,
        &[unrelated],
        &[entry],
        distinct,
    );
    assert_eq!(
        world
            .source_relations
            .refresh_seed_watches(&inputs, [unrelated, entry], empty),
        vec![target.clone()]
    );
    assert_eq!(read(&mut world, &inputs), vec![(entry.clone(), vec![distinct])]);

    let another_nonempty = world.types_mut().cons_cell(distinct, empty);
    let replacement = Job::SeedActivation(unrelated.clone());
    mark(
        &mut world,
        &mut inputs,
        replacement.clone(),
        &[entry],
        &[entry],
        another_nonempty,
    );
    assert!(
        world
            .source_relations
            .refresh_seed_watches(&inputs, [entry], empty)
            .is_empty(),
        "a different unsupported carrier cannot produce a source certificate"
    );
    assert_eq!(read(&mut world, &inputs), vec![(entry.clone(), vec![another_nonempty])]);
    mark(&mut world, &mut inputs, Job::SeedRoot(root), &[], &[entry], empty);
    assert_eq!(
        world.source_relations.refresh_seed_watches(&inputs, [entry], empty),
        vec![target.clone()],
        "an eligible seed joining unsupported siblings may change the certificate"
    );
    mark(&mut world, &mut inputs, replacement, &[entry], &[entry], distinct);
    assert_eq!(
        world.source_relations.refresh_seed_watches(&inputs, [entry], empty),
        vec![target.clone()],
        "while an eligible seed is present, its unsupported siblings can affect publication"
    );

    mark(
        &mut world,
        &mut inputs,
        Job::AnalyzeActivation(right.clone()),
        &[target],
        &[],
        empty,
    );
    assert_eq!(
        world.source_relations.refresh_seed_watches(&inputs, [target], empty),
        vec![target.clone()]
    );
    assert!(!world.source_relations.seed_watches.contains_key(target));
    assert!(!world.source_relations.watched_by.contains_key(right));
}

#[test]
fn rediscovering_the_same_static_component_keeps_its_seed_proof() {
    let mut world = World::new();
    let root = world.submit_root(None, "scan".to_owned(), 1, ExecutableNeed::Value);
    let function = world.root_function(root);
    let empty = world.types_mut().empty_list();
    let cycle = Rc::new(Cycle {
        positions: BTreeMap::from([(function, ArgumentSlot(0))]),
        consumers: BTreeSet::from([function]),
        preserved: BTreeSet::new(),
    });
    let description = Description {
        members: vec![function],
        cycle: Some(cycle.clone()),
    };
    let relations = &mut world.source_relations;
    relations.descriptions.insert(function, Rc::new(description));
    relations.solutions.entry(function).or_default().insert(
        vec![empty],
        Solution {
            cycle: cycle.clone(),
            rows: Err(super::lower::StackProofFailure::InputStackNotEmpty),
            reads: RecordedReads::default(),
        },
    );
    relations.invalidate_member(function);
    let proof = &world.source_relations.solutions[&function][&vec![empty]];
    assert!(proof.current(&world, &cycle));
    let changed = Cycle {
        positions: cycle.positions.clone(),
        consumers: BTreeSet::new(),
        preserved: BTreeSet::new(),
    };
    assert!(
        !proof.current(&world, &changed),
        "the result belongs to the original stack equation"
    );
}

#[test]
fn origin_fact_rebases_reader_only_when_seed_proof_can_change() {
    let mut world = World::new();
    let root = world.submit_root(None, "scan".to_owned(), 1, ExecutableNeed::Value);
    let function = world.root_function(root);
    let empty = world.types_mut().empty_list();
    let first = world.types_mut().atom_lit("first");
    let second = world.types_mut().cons_cell(first, empty);
    let key = ActivationKey::from_inputs(root, function, &[empty], world.types_mut());
    let cycle = Rc::new(Cycle {
        positions: BTreeMap::from([(function, ArgumentSlot(0))]),
        consumers: BTreeSet::from([function]),
        preserved: BTreeSet::new(),
    });
    let publisher = Job::SeedRoot(root);
    let reader = Job::LowerFunction(function);
    let source = FactKey::StaticReach(function);
    let publish_source = |world: &mut World| {
        world.complete_job(
            Job::DeriveStaticReach(function),
            JobEffects {
                outputs: vec![source.clone()],
                changed: vec![source.clone()],
                ..JobEffects::default()
            },
        );
    };
    let feed = |world: &mut World, carrier: Option<Ty>| {
        world.complete_job(
            publisher.clone(),
            JobEffects {
                reads: vec![FactUse::current(source.clone())],
                activation_input_contributions: carrier.into_iter().map(|ty| (key.clone(), vec![ty].into())).collect(),
                ..JobEffects::default()
            },
        )
    };
    let observe = |world: &mut World, carrier: Option<Ty>| {
        let mut uses = UseCollector::new(reader.clone());
        let seeds = world
            .source_relations
            .seeds(&world.activation_inputs, &key, &cycle, &mut uses, |fact| {
                world
                    .work_graph
                    .facts()
                    .revision(&DependencyKey::Fact(fact.clone()))
                    .is_some()
            });
        assert_eq!(
            seeds,
            carrier
                .into_iter()
                .map(|ty| (key.clone(), vec![ty]))
                .collect::<Vec<_>>()
        );
        let (reads, waits) = uses.into_reads_waits();
        assert!(waits.is_empty());
        world.complete_job(
            reader.clone(),
            JobEffects {
                reads,
                ..JobEffects::default()
            },
        );
        while world.work_graph.pop().is_some() {}
    };

    publish_source(&mut world);
    feed(&mut world, Some(first));
    observe(&mut world, Some(first));
    feed(&mut world, Some(first));
    assert!(world.has_fact(&FactKey::StackOrigins(key.clone())));
    observe(&mut world, Some(first));

    for (carrier, changes) in [
        (Some(second), false),
        (Some(empty), true),
        (None, true),
        (Some(empty), true),
    ] {
        publish_source(&mut world);
        assert!(world.work_graph.rebased(&publisher));
        let applied = feed(&mut world, carrier);
        let wakes = applied.wakes.iter().any(|wake| wake.job == reader);
        assert_eq!(wakes, changes, "seed replacement {carrier:?}");
        observe(&mut world, carrier);
    }
}
