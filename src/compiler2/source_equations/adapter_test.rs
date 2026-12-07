use super::super::PublishedRows;
use super::super::lower::{ProofReads, templates};
use super::*;
use crate::compiler2::drive_harness::{FunctionCapture, assert_resolved, function_id};
use crate::compiler2::{CodeSubmission, Compiler2, Job};
use crate::telemetry::ConfiguredTelemetry;

fn atom(name: &str) -> Value {
    Value::Literal(GroundValue::Atom(name.to_owned()))
}

#[test]
fn guard_labels_respect_runtime_atom_equality_and_binary_alignment() {
    let mut world = World::new();
    let mut symbols = Symbols {
        sites: HashMap::default(),
        labels: Vec::new(),
        ordinary: HashMap::default(),
    };
    let truth = symbols.ordinary(&atom("true")).unwrap();
    let named_truth = symbols.ordinary(&Value::Literal(GroundValue::Bool(true))).unwrap();
    assert_eq!(truth, named_truth);
    let bytes = symbols
        .ordinary(&Value::Literal(GroundValue::Binary(vec![48])))
        .unwrap();
    let typed_bytes = symbols
        .ordinary(&Value::Literal(GroundValue::Utf8Binary(vec![48])))
        .unwrap();
    assert_eq!(bytes, typed_bytes);
    let types = world.types_mut();
    let binary = types.str_t();
    let broad_bits = types.bitstring();
    let partial_byte = types.bitstring_of_len(Some(1));
    let by_type = Region::Type(binary);
    assert_eq!(
        verdict(world.types_mut(), &symbols.labels[bytes.0], &by_type),
        GuardAnswer::Holds
    );
    assert_eq!(
        verdict(world.types_mut(), &Label::Kind(partial_byte), &by_type),
        GuardAnswer::Fails
    );
    assert_eq!(
        verdict(world.types_mut(), &Label::Kind(broad_bits), &by_type),
        GuardAnswer::Unknown
    );
    assert!(symbols.ordinary(&Value::Opaque).is_err());
}

#[test]
fn a_negative_projected_test_also_accepts_a_missing_cell() {
    let mut world = World::new();
    let from = FiniteFunction(0);
    let to = FiniteFunction(1);
    let labels = [
        Label::Ground(GroundValue::Atom("wanted".into())),
        Label::Ground(GroundValue::Atom("other".into())),
    ];
    let transfers = guards(
        world.types_mut(),
        &labels,
        &[Guard(
            Value::Cell(CellIndex(0)),
            Region::Equal(ComparisonValue::Const(GroundValue::Atom("wanted".into()))),
            false,
        )],
        Transfer {
            from,
            to,
            operands: Vec::new(),
            stack: Vec::new(),
            destination: Vec::new(),
            prefix: Vec::new(),
            retain: 0,
        },
    )
    .unwrap();
    let graph = FiniteGraph {
        labels: labels.len(),
        functions: vec![Function { live: Vec::new() }, Function { live: Vec::new() }],
        seeds: [vec![], vec![LabelId(0)], vec![LabelId(1)]]
            .into_iter()
            .map(|stack| FiniteSeed {
                function: from,
                operands: Vec::new(),
                stack,
            })
            .collect(),
        transfers,
    };
    let result = graph
        .solve_with_publications(&vec![0; graph.transfers.len()], &[to])
        .unwrap();
    let admitted = result
        .publications
        .iter()
        .map(|publication| result.controls[publication.target.0].seed)
        .collect::<BTreeSet<_>>();
    assert_eq!(admitted, BTreeSet::from([SeedIndex(0), SeedIndex(2)]));
}

#[test]
fn typed_stack_rows_keep_control_operands_and_preserve_an_opaque_column() {
    let mut world = World::new();
    let function = FunctionId::from_coordinate(1);
    let f = FiniteFunction(0);
    let [initial, short, long, frame, opaque] = [0, 1, 2, 3, 4].map(LabelId);
    let labels = vec![
        Label::Ground(GroundValue::Atom("initial".into())),
        Label::Ground(GroundValue::Atom("short".into())),
        Label::Ground(GroundValue::Atom("long".into())),
        Label::Ground(GroundValue::Atom("frame".into())),
        Label::Callable(0),
    ];
    let transfer = |destination, length| Transfer {
        from: f,
        to: f,
        operands: vec![OperandFilter {
            argument: ArgumentSlot(1),
            permitted: vec![initial],
        }],
        stack: Vec::new(),
        destination: vec![Term::Label(destination), Term::Argument(ArgumentSlot(3))],
        prefix: vec![Term::Label(frame); length],
        retain: 0,
    };
    let graph = FiniteGraph {
        labels: labels.len(),
        functions: vec![Function {
            live: vec![ArgumentSlot(1), ArgumentSlot(3)],
        }],
        seeds: vec![FiniteSeed {
            function: f,
            operands: vec![initial, opaque],
            stack: Vec::new(),
        }],
        transfers: vec![transfer(short, 1), transfer(long, 2)],
    };
    let adapted = Adapted {
        materialized: Default::default(),
        graph,
        functions: vec![function],
        labels,
        widths: vec![0, 0],
        recipes: vec![Vec::new(), Vec::new()],
        sites_by_transfer: [1, 2]
            .map(|site| PublishingSite {
                source: function,
                entry: ControlEntryId::from_u32(site),
                destination: function,
            })
            .to_vec(),
        known_sites: [1, 2]
            .map(|site| PublishingSite {
                source: function,
                entry: ControlEntryId::from_u32(site),
                destination: function,
            })
            .into_iter()
            .collect(),
    };
    let typed = adapted.solve(&mut world).unwrap();
    let rows = &typed[0].sites;
    let types = world.types_mut();
    let short = types.atom_lit("short");
    let long = types.atom_lit("long");
    let frame = types.atom_lit("frame");
    let nil = types.empty_list();
    let one = types.cons_cell(frame, nil);
    let two = types.cons_cell(frame, one);
    assert_eq!(rows.len(), 2);
    for (site, tag, expected, wrong) in [(1, short, one, two), (2, long, two, one)] {
        let site = PublishingSite {
            source: function,
            entry: ControlEntryId::from_u32(site),
            destination: function,
        };
        let [row] = rows[&site].as_slice() else {
            panic!("expected one reached site row");
        };
        assert_eq!(
            row.destination.operands,
            [(ArgumentSlot(1), Some(tag)), (ArgumentSlot(3), None)]
        );
        assert!(types.is_equivalent(&row.destination.stack.unwrap(), &expected));
        assert!(types.is_disjoint(&row.destination.stack.unwrap(), &wrong));
    }
}

#[test]
fn publishing_sites_keep_sibling_stacks_separate_at_one_target_control() {
    let mut world = World::new();
    let source = FunctionId::from_coordinate(1);
    let destination = FunctionId::from_coordinate(2);
    let sites = [1, 2, 3, 4].map(|entry| PublishingSite {
        source,
        entry: ControlEntryId::from_u32(entry),
        destination,
    });
    let [input, output, frame, opaque] = [0, 1, 2, 3].map(LabelId);
    let transfer = |prefix| Transfer {
        from: FiniteFunction(0),
        to: FiniteFunction(1),
        operands: Vec::new(),
        stack: Vec::new(),
        destination: vec![Term::Label(output)],
        prefix,
        retain: 0,
    };
    let adapted = Adapted {
        materialized: Default::default(),
        graph: FiniteGraph {
            labels: 4,
            functions: vec![
                Function {
                    live: vec![ArgumentSlot(1)],
                },
                Function {
                    live: vec![ArgumentSlot(0)],
                },
            ],
            seeds: vec![FiniteSeed {
                function: FiniteFunction(0),
                operands: vec![input],
                stack: Vec::new(),
            }],
            transfers: vec![
                transfer(vec![Term::Label(frame)]),
                transfer(vec![Term::Label(frame); 2]),
                transfer(vec![Term::Label(opaque)]),
                Transfer {
                    destination: vec![Term::Label(opaque)],
                    ..transfer(vec![Term::Label(opaque)])
                },
            ],
        },
        functions: vec![source, destination],
        labels: vec![
            Label::Ground(GroundValue::Atom("input".into())),
            Label::Ground(GroundValue::Atom("output".into())),
            Label::Ground(GroundValue::Atom("frame".into())),
            Label::Callable(0),
        ],
        widths: vec![0; 4],
        recipes: vec![Vec::new(), Vec::new(), Vec::new(), Vec::new()],
        sites_by_transfer: vec![sites[0], sites[1], sites[3], sites[3]],
        known_sites: sites.into_iter().collect(),
    };
    // The aggregate destination additionally carries an unmaterializable
    // stack. That site cannot erase the siblings' independent proofs.
    let mut relations = adapted.solve(&mut world).unwrap();
    let sites_by_key = &relations[0].sites;
    let types = world.types_mut();
    let input = types.atom_lit("input");
    let output = types.atom_lit("output");
    let frame = types.atom_lit("frame");
    let nil = types.empty_list();
    let one = types.cons_cell(frame, nil);
    let two = types.cons_cell(frame, one);
    for (site, length, correct, wrong) in [(sites[0], 1, one, two), (sites[1], 2, two, one)] {
        let [row] = sites_by_key[&site].as_slice() else {
            panic!("expected one witnessed publication")
        };
        assert_eq!(row.source_operands, [(ArgumentSlot(1), Some(input))]);
        assert_eq!(row.destination.operands, [(ArgumentSlot(0), Some(output))]);
        assert_eq!(row.written, length);
        assert!(types.is_equivalent(&row.destination.stack.unwrap(), &correct));
        assert!(types.is_disjoint(&row.destination.stack.unwrap(), &wrong));
    }
    assert!(sites_by_key[&sites[2]].is_empty());
    let unknown_stack = &sites_by_key[&sites[3]];
    assert_eq!(unknown_stack.len(), 2);
    assert!(unknown_stack.iter().all(|row| row.destination.stack.is_none()));
    assert!(
        unknown_stack
            .iter()
            .any(|row| row.destination.operands == [(ArgumentSlot(0), Some(output))])
    );
    assert!(
        unknown_stack
            .iter()
            .any(|row| row.destination.operands == [(ArgumentSlot(0), None)])
    );

    let genuine = types.atom_lit("genuine");
    let actual_key = types.union(output, genuine);
    let actual_stack = types.union(nil, one);
    let family = super::super::FamilyInputs {
        cycle: std::rc::Rc::new(super::super::Cycle {
            positions: BTreeMap::from([(source, ArgumentSlot(0)), (destination, ArgumentSlot(1))]),
            consumers: vec![destination],
            preserved: BTreeSet::new(),
        }),
        seeds: vec![(
            crate::compiler2::ActivationKey::from_inputs(crate::compiler2::RootId::for_test(0), source, &[], types),
            Vec::new(),
            Some(std::rc::Rc::new(relations.remove(0))),
        )],
    };
    let PublishedRows {
        solved_stack: closed,
        rows,
    } = family
        .publish(types, sites[3], |_| None, &[actual_key, actual_stack])
        .unwrap();
    assert_eq!(closed, None);
    assert!(
        rows.contains(&vec![actual_key, actual_stack]),
        "the wholly unknown alternative keeps the genuine key and nullable stack"
    );
    assert!(rows.contains(&vec![output, actual_stack]));
    // A known disjoint scalar cannot erase the unknown alternative.
    let genuine = types.atom_lit("genuine");
    let PublishedRows {
        solved_stack: closed,
        rows,
    } = family.publish(types, sites[3], |_| None, &[genuine, nil]).unwrap();
    assert_eq!((closed, rows), (None, vec![vec![genuine, nil]]));
}

#[test]
fn lowered_frame_keeps_the_saved_argument_across_push_and_pop() {
    let source = r#"
def walk(<<0, rest::binary>>, [] = xs, acc), do: walk(rest, [:frame, acc | xs], :inside)
def walk(<<1, rest::binary>>, [:frame, saved | tail], _), do: walk(rest, tail, saved)
def walk(<<>>, xs, acc), do: {xs, acc}
"#;
    let tel = ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&tel);
    let mut compiler = Compiler2::new(tel);
    let source = compiler.submit_code(CodeSubmission {
        name: Some("native-lowered-adapter.fz".into()),
        text: source.into(),
    });
    assert_resolved(compiler.drive(), "source indexing");
    compiler.demand(Job::ScopeCode(source));
    assert_resolved(compiler.drive(), "function scope");
    let f = function_id(&functions, "walk", 3);
    compiler.demand(Job::LowerFunction(f));
    assert_resolved(compiler.drive(), "function lowering");
    let world = compiler.world_mut();
    let original = vec![Value::Kind(world.types_mut().str_t()), Value::Empty, atom("saved")];
    let entry = Entry {
        function: f,
        operands: original.clone(),
    };
    let carriers = BTreeMap::from([(f, ArgumentSlot(1))]);
    let (edges, _) = templates(world, &carriers, f, &original, &mut ProofReads::default()).unwrap();
    let adapted = build(world, &carriers, &edges, &[entry], &[(f, ArgumentSlot(2))]).unwrap();
    let relation = adapted.solve(world).unwrap().pop().unwrap();
    let rows = || relation.sites.values().flatten().map(|row| &row.destination);
    let types = world.types_mut();
    let saved = types.atom_lit("saved");
    let inside = types.atom_lit("inside");
    let frame = types.atom_lit("frame");
    let nil = types.empty_list();
    let unknown = types.any();
    let ends_in_saved = types.cons_cell(saved, unknown);
    let pushed = types.cons_cell(frame, ends_in_saved);
    assert!(rows().any(|row| {
        row.operands.contains(&(ArgumentSlot(2), Some(saved)))
            && row.stack.is_some_and(|stack| types.is_equivalent(&stack, &nil))
    }));
    assert!(rows().any(|row| {
        row.operands.contains(&(ArgumentSlot(2), Some(inside)))
            && row.stack.is_some_and(|stack| types.is_subtype(&stack, &pushed))
    }));

    let push_pair = Edge {
        source: f,
        destination: f,
        site: ControlEntryId::from_u32(1),
        tests: vec![Guard(Value::Stack(CellIndex(0)), Region::List(ListRegion::Empty), true)],
        operands: vec![
            Value::Kind(world.types_mut().str_t()),
            Value::Cons(std::rc::Rc::new((
                Value::Tuple(vec![
                    Value::Tuple(vec![Value::Argument(ArgumentSlot(2)), Value::Argument(ArgumentSlot(2))]),
                    Value::Argument(ArgumentSlot(2)),
                ]),
                Value::Stack(CellIndex(0)),
            ))),
            atom("inside"),
        ],
    };
    let entries = ["one", "two"].map(|name| Entry {
        function: f,
        operands: vec![Value::Kind(world.types_mut().str_t()), Value::Empty, atom(name)],
    });
    let adapted = build(world, &carriers, &[push_pair], &entries, &[(f, ArgumentSlot(2))]).unwrap();
    let result = adapted.graph.solve_with_observed_cells(&adapted.widths).unwrap();
    let records = (0..2)
        .map(SeedIndex)
        .flat_map(|seed| witness_records(&adapted.site_witnesses(&result, |index| index, seed), seed))
        .collect::<Vec<_>>();
    assert_eq!(records.len(), 4);
    for record in records
        .iter()
        .filter(|record| matches!(record.operands.first(), Some(SiteOperand::Local(_))))
    {
        let [SiteOperand::Local(inner), SiteOperand::Label(value)] = record.operands[..] else {
            panic!("nested local construction lost its witness");
        };
        let inner = records
            .iter()
            .find(|entry| entry.seed == record.seed && entry.witness == record.witness && entry.label == inner)
            .unwrap();
        assert_eq!(inner.operands, [SiteOperand::Label(value), SiteOperand::SameValue(0)]);
    }

    let support = |world: &mut World, seed| {
        let controls = result
            .controls
            .iter()
            .zip(&result.stacks.entries)
            .filter(|(control, _)| control.seed == seed);
        let roots = controls.clone().filter_map(|(_, entry)| *entry).collect();
        let labels = controls
            .flat_map(|(control, _)| control.operands.iter().copied())
            .collect();
        let witnesses = adapted.site_witnesses(&result, |index| index, seed);
        adapted.stack_support(world, &result, roots, labels, witnesses).unwrap()
    };
    let first = support(world, SeedIndex(0));
    let other_seed = support(world, SeedIndex(1));
    let repeated = support(world, SeedIndex(0));
    assert_ne!(
        first.labels, other_seed.labels,
        "a different reached constructor uses its own payload"
    );
    assert_eq!(first.labels, repeated.labels);
    assert_eq!(first.states, repeated.states);
    assert!(
        std::ptr::eq(first.labels.as_ptr(), repeated.labels.as_ptr()),
        "the same complete witness layout should reuse the typed data"
    );
    assert!(
        std::ptr::eq(first.states.as_ptr(), repeated.states.as_ptr()),
        "the same typed equations should reuse the solved states"
    );
}
