use super::*;
use crate::ast::{Pattern, Spanned, Var};
use crate::compiler2::ValueId;
use crate::compiler2::World;
use crate::compiler2::transport::{LaneDescr, ShapeDescr, ShapeId, TransportClass, TransportLayout};
use crate::dispatch_matrix::pattern::{PatternRow, SourcePatternRows, pattern_dispatch_from_source};
use fz_runtime::counting::Counting;

/// A head over `input_count` inputs, one row per clause and one pattern per
/// input in each row.
fn plan_over_inputs(input_count: usize, rows: Vec<Vec<Pattern>>) -> PatternDispatchPlan<Ty> {
    pattern_dispatch_from_source(SourcePatternRows::lexical(
        input_count,
        rows.into_iter()
            .enumerate()
            .map(|(body_id, patterns)| PatternRow {
                patterns: patterns.into_iter().map(Spanned::dummy).collect(),
                preconditions: Vec::new(),
                guard: None,
                body_id: body_id as u32,
            })
            .collect(),
    ))
    .expect("the head compiles")
}

fn one_input_plan(patterns: Vec<Pattern>) -> PatternDispatchPlan<Ty> {
    plan_over_inputs(1, patterns.into_iter().map(|pattern| vec![pattern]).collect())
}

/// An entry head whose captures arrive as leading inputs, pinning the one
/// that delivers `want`.
fn entry_plan_pinning_input_zero() -> PatternDispatchPlan<Ty> {
    pattern_dispatch_from_source(SourcePatternRows::entry(
        2,
        vec![PatternRow {
            patterns: vec![
                Spanned::dummy(Pattern::Wildcard),
                Spanned::dummy(Pattern::Pinned(Var::user("want"))),
            ],
            preconditions: Vec::new(),
            guard: None,
            body_id: 0,
        }],
        vec![(Var::user("want"), 0)],
    ))
    .expect("an entry head that pins a delivered input compiles")
}

/// One live door: a running process, the world its types come from, and the
/// program, module and transport store a run reads alongside its operands.
struct Door {
    runtime: IrInterpRuntime,
    world: World,
    program: BackendProgram,
    transport: TransportStore,
    module: Module,
}

impl Door {
    fn new() -> Self {
        let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
        runtime.current_proc = runtime.process_ptr(1).unwrap();
        Self {
            runtime,
            world: World::new(),
            program: crate::compiler2::BackendProgram::empty_for_test(),
            transport: TransportStore::new(&mut crate::compiler2::Types::new()),
            module: Module::default(),
        }
    }

    fn proc(&self) -> *mut Process {
        self.runtime.cur_proc()
    }

    /// A tuple shape whose every field is one integer lane, the form a caller
    /// delivers a tuple in when nothing forced it onto the heap.
    fn int_lane_tuple(&mut self, arity: usize) -> ShapeId {
        let int = self.world.types_mut().int();
        let lane = self.transport.interners_mut().intern_lane(LaneDescr {
            ty: int,
            class: TransportClass::Value,
        });
        let field = self.transport.interners_mut().intern_shape(ShapeDescr::Lane(lane));
        self.transport.interners_mut().intern_shape(ShapeDescr::Tuple(
            std::iter::repeat_n(TransportLayout::structural(field), arity)
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        ))
    }

    /// Decide one plan against these inputs and these operands.
    fn decide<'a>(
        &'a mut self,
        plan: &'a PatternDispatchPlan<Ty>,
        inputs: &'a [Option<BackendBoundValue>],
        values: &'a DispatchValues<'a>,
    ) -> Result<Option<Decided<'a>>, String> {
        let operands = values.over(&self.transport, inputs);
        Dispatch::new(
            &mut self.runtime,
            self.world.types(),
            &self.program,
            &self.module,
            plan,
            operands,
        )
        .run()
    }
}

/// The subject a plan names for one of its inputs.
fn input_subject(plan: &PatternDispatchPlan<Ty>, ordinal: u32) -> SubjectId {
    plan.graph
        .subjects
        .iter()
        .find(|subject| matches!(subject.source, SubjectSource::Input { ordinal: read } if read == ordinal))
        .expect("the plan reads that input")
        .id
}

/// The subject a plan names for one field of its tuple input.
fn tuple_field_subject(plan: &PatternDispatchPlan<Ty>, index: u32) -> SubjectId {
    plan.graph
        .subjects
        .iter()
        .find(|subject| {
            matches!(&subject.source, SubjectSource::Projection(projection)
                if matches!(projection.kind, ProjectionKind::TupleField(field) if field == index))
        })
        .expect("the plan projects that tuple field")
        .id
}

/// The subjects a plan extracts out of a bitstring input.
fn bitstring_field_subjects(plan: &PatternDispatchPlan<Ty>) -> Vec<SubjectId> {
    plan.graph
        .subjects
        .iter()
        .filter(|subject| {
            matches!(&subject.source, SubjectSource::Projection(projection)
                if matches!(projection.kind, ProjectionKind::BitstringField(_)))
        })
        .map(|subject| subject.id)
        .collect()
}

/// One byte of a bitstring pattern, bound to a name.
fn byte_field(name: &str) -> crate::ast::PatternField {
    crate::ast::BitField {
        value: Spanned::dummy(Pattern::Var(Var::user(name))),
        spec: crate::ast::BitFieldSpec {
            size: Some(crate::ast::PatternBitSize::Literal(8)),
            ..Default::default()
        },
    }
}

/// A map pattern keyed by a binary, which is what makes a plan carry a
/// prepared key.
fn binary_key_pattern(key: &str, bind: &str) -> Pattern {
    Pattern::Map(vec![(
        Spanned::dummy(Pattern::Binary(key.as_bytes().to_vec())),
        Spanned::dummy(Pattern::Var(Var::user(bind))),
    )])
}

fn bitstring_value(proc: *mut Process, bytes: &[u8]) -> AnyValue {
    let word = fz_runtime::ir_runtime::fz_alloc_bitstring_const(
        proc,
        bytes.as_ptr() as u64,
        bytes.len() as u64,
        (bytes.len() * 8) as u64,
    );
    interp_value_from_ref_word(word, "test bitstring").expect("a bitstring value")
}

fn map_with_binary_key(proc: *mut Process, key: &str, value: i64) -> AnyValue {
    let empty = fz_runtime::ir_runtime::fz_map_empty(proc);
    let key = bitstring_value(proc, key.as_bytes()).value(proc).expect("a binary key");
    let map = fz_runtime::ir_runtime::fz_map_put(
        proc,
        empty,
        key.raw(),
        u64::from(key.kind().tag()),
        value as u64,
        u64::from(fz_runtime::any_value::ValueKind::INT.tag()),
    );
    interp_value_from_ref_word(map, "test map").expect("a map value")
}

/// How many bitstrings this process has put on its heap. A prepared binary
/// key is one of them, which is what makes building one observable.
fn bitstring_allocs(proc: *mut Process) -> u64 {
    unsafe { &*proc }.node.alloc_stats().bitstring.allocs
}

/// How many refs to off-heap binaries the process has built: one per binary
/// too long to live inline.
fn binref_allocs(proc: *mut Process) -> u64 {
    unsafe { &*proc }.node.alloc_stats().binref.allocs
}

/// An input the plan reads that never arrived is a disagreement between the
/// plan and its caller, not a subject that simply failed its test.
#[test]
fn an_input_the_plan_reads_but_never_received_stops_the_run() {
    let plan = one_input_plan(vec![Pattern::Tuple(vec![Spanned::dummy(Pattern::Wildcard)])]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    let error = door
        .decide(&plan, &[], &values)
        .err()
        .expect("the plan reads the only input, which was never delivered");
    assert_eq!(error, "dispatch reads input 0, which did not arrive");
}

/// The door answers which clause of a multi-clause plan the operands chose.
#[test]
fn the_door_decides_which_clause_the_operands_choose() {
    let plan = one_input_plan(vec![Pattern::Int(1), Pattern::Var(Var::user("other"))]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    for (input, expected_body) in [(1, 0u32), (2, 1)] {
        let inputs = [Some(BackendBoundValue::Runtime(AnyValue::Int(input)))];
        let decided = door
            .decide(&plan, &inputs, &values)
            .expect("the plan decides")
            .expect("a clause matched");
        assert_eq!(
            plan.body_id(decided.outcome()),
            expected_body,
            "the door answers the clause the operands chose"
        );
    }
}

/// The outcome's arguments are read off the decision itself: the bindings a
/// winning clause carries name subjects, and the run that decided produces
/// them from the operands it already holds.
#[test]
fn an_outcome_argument_reads_the_run_that_decided_it() {
    let plan = one_input_plan(vec![Pattern::Int(1), Pattern::Var(Var::user("other"))]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    let inputs = [Some(BackendBoundValue::Runtime(AnyValue::Int(7)))];
    let mut decided = door
        .decide(&plan, &inputs, &values)
        .expect("the plan decides")
        .expect("a clause matched");
    let binding = plan
        .outcome(decided.outcome())
        .expect("a winning outcome")
        .bindings
        .first()
        .expect("the matching clause binds its variable")
        .clone();
    let bound = decided
        .subject_word(binding.source)
        .expect("the decision holds the subject");
    assert_eq!(
        bound.as_i64(),
        Some(7),
        "the winning outcome's argument comes from the operands the run decided on"
    );
}

/// One pin, two doors: an entry plan reads it out of the input that
/// delivered it and a match site reads it out of its environment, through
/// the same operand builder.
#[test]
fn a_pin_comes_from_an_input_ordinal_or_from_an_environment_value() {
    let entry_plan = entry_plan_pinning_input_zero();
    let site_plan = one_input_plan(vec![Pattern::Pinned(Var::user("want"))]);
    let door = Door::new();
    let want = AnyValue::Int(41);

    let inputs = [Some(BackendBoundValue::Runtime(want)), None];
    let from_input = dispatch_values(
        door.proc(),
        &door.transport,
        &entry_plan,
        DispatchSource::Inputs(&inputs),
    )
    .expect("the delivering input supplies the pin");

    let value = ValueId::from_u32(3);
    let mut env = Frame::sized(crate::compiler2::BackendExecutable::TEST_VALUE_COUNT);
    env.insert(value, BackendBoundValue::Runtime(want));
    let bindings = DispatchBindings {
        pinned: vec![value],
        prepared: Vec::new(),
    };
    let from_env = dispatch_values(
        door.proc(),
        &door.transport,
        &site_plan,
        DispatchSource::Bound {
            env: &env,
            bindings: &bindings,
        },
    )
    .expect("the named environment value supplies the pin");

    assert_eq!(
        from_input.pinned.len(),
        1,
        "an entry plan's pin is one operand beyond its inputs"
    );
    assert_eq!(
        from_input.pinned[0].as_i64(),
        from_env.pinned[0].as_i64(),
        "both doors hand the executor the same pinned word"
    );
}

/// A pin is compared whole, so a delivering input that arrived as lanes
/// carries no operand for it, and the refusal names the pin.
#[test]
fn a_pin_whose_input_arrives_in_lane_form_is_refused_by_name() {
    let plan = entry_plan_pinning_input_zero();
    let mut door = Door::new();
    let nothing = door.transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let tuple = door
        .transport
        .interners_mut()
        .intern_shape(ShapeDescr::Tuple(Box::from([TransportLayout::structural(nothing)])));
    let inputs = [
        Some(BackendBoundValue::Transport {
            shape: tuple,
            lanes: Vec::new(),
        }),
        None,
    ];
    let error = dispatch_values(door.proc(), &door.transport, &plan, DispatchSource::Inputs(&inputs))
        .expect_err("a lane-form input holds no single word to compare against");
    assert_eq!(error, "dispatch pin `want` has no runtime argument operand");
}

/// A test that misses leaves nothing of what it produced.
///
/// The arity question resolves the input to ask it, and then misses. The
/// arm that gets its turn next reads a state that holds no answer from the
/// arm that lost, so nothing a failed question decided can decide anything
/// after it.
#[test]
fn a_failed_test_undoes_the_subjects_it_produced() {
    let plan = one_input_plan(vec![
        Pattern::Tuple(vec![Spanned::dummy(Pattern::Int(1))]),
        Pattern::Var(Var::user("other")),
    ]);
    let mut door = Door::new();
    let pair = door.int_lane_tuple(2);
    let values = DispatchValues::default();
    let inputs = [Some(BackendBoundValue::Transport {
        shape: pair,
        lanes: vec![AnyValue::Int(9), AnyValue::Int(8)],
    })];
    let decided = door
        .decide(&plan, &inputs, &values)
        .expect("the plan decides")
        .expect("the wildcard arm matches");
    assert_eq!(
        plan.body_id(decided.outcome()),
        1,
        "a two-field tuple answers no one-field tuple question"
    );
    assert!(
        decided.run.state.get(input_subject(&plan, 0)).is_none(),
        "the input the failed arity test resolved is not carried past it"
    );
}

/// A branch that is taken keeps what its test learned.
///
/// The arity question matches and projects both fields; the literal
/// question after it misses. The fields stay, because the branch that
/// produced them is the branch the walk took, and the question after the
/// miss reads them instead of projecting them again.
#[test]
fn a_taken_branch_keeps_what_its_test_learned() {
    let plan = one_input_plan(vec![
        Pattern::Tuple(vec![Spanned::dummy(Pattern::Int(1)), Spanned::dummy(Pattern::Wildcard)]),
        Pattern::Var(Var::user("other")),
    ]);
    let mut door = Door::new();
    let pair = door.int_lane_tuple(2);
    let values = DispatchValues::default();
    let inputs = [Some(BackendBoundValue::Transport {
        shape: pair,
        lanes: vec![AnyValue::Int(9), AnyValue::Int(8)],
    })];
    let decided = door
        .decide(&plan, &inputs, &values)
        .expect("the plan decides")
        .expect("the wildcard arm matches");
    assert_eq!(
        plan.body_id(decided.outcome()),
        1,
        "field 0 is 9, so the literal arm loses"
    );
    for (index, expected) in [(0u32, 9i64), (1, 8)] {
        let field = tuple_field_subject(&plan, index);
        assert_eq!(
            decided
                .run
                .state
                .get(field)
                .and_then(BackendBoundValue::runtime_word)
                .and_then(|word| word.as_i64()),
            Some(expected),
            "the arity test that matched keeps the field it projected"
        );
    }
}

/// A field a failing bitstring shape extracted is not visible to the next
/// arm.
///
/// Reading a bitstring binds field by field, so a shape that fails on its
/// last field has already bound the ones before it. Those bindings belong
/// to the arm that failed, and the arm that wins never sees them.
#[test]
fn a_bitstring_field_a_failed_shape_extracted_is_not_visible_to_the_next_arm() {
    let plan = one_input_plan(vec![
        Pattern::Bitstring(vec![byte_field("first"), byte_field("second")]),
        Pattern::Var(Var::user("other")),
    ]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    let inputs = [Some(BackendBoundValue::Runtime(bitstring_value(door.proc(), b"a")))];
    let fields = bitstring_field_subjects(&plan);
    assert_eq!(fields.len(), 2, "the shape names one subject per field");
    let decided = door
        .decide(&plan, &inputs, &values)
        .expect("the plan decides")
        .expect("the wildcard arm matches");
    assert_eq!(plan.body_id(decided.outcome()), 1, "one byte answers no two-byte shape");
    for field in fields {
        assert!(
            decided.run.state.get(field).is_none(),
            "a field the failed shape read is gone with it"
        );
    }
}

/// The rest of a binary, bound to a name.
fn rest_field(name: &str) -> crate::ast::PatternField {
    crate::ast::BitField {
        value: Spanned::dummy(Pattern::Var(Var::user(name))),
        spec: crate::ast::BitFieldSpec {
            ty: crate::ast::BitType::Binary,
            ..Default::default()
        },
    }
}

impl Door {
    /// Decide a plan whose winning outcome reads `subjects`.
    fn decide_reading<'a>(
        &'a mut self,
        plan: &'a PatternDispatchPlan<Ty>,
        inputs: &'a [Option<BackendBoundValue>],
        values: &'a DispatchValues<'a>,
        subjects: Vec<SubjectId>,
    ) -> Decided<'a> {
        let operands = values.over(&self.transport, inputs);
        Dispatch::new(
            &mut self.runtime,
            self.world.types(),
            &self.program,
            &self.module,
            plan,
            operands,
        )
        .reading(subjects)
        .run()
        .expect("the plan decides")
        .expect("the clause matches")
    }
}

/// A rest the winning outcome reads is held as a cursor, the binary it is
/// read from and the bit position it starts at, like any other value the
/// state holds, and nothing is built for it.
#[test]
fn a_matched_rest_is_held_as_a_cursor_value() {
    let plan = one_input_plan(vec![Pattern::Bitstring(vec![byte_field("first"), rest_field("rest")])]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    let source = bitstring_value(door.proc(), b"abcd");
    let inputs = [Some(BackendBoundValue::Runtime(source))];
    let rest = *bitstring_field_subjects(&plan)
        .last()
        .expect("the shape names the rest");
    let allocs = bitstring_allocs(door.proc());
    let cursor = door.transport.binary_cursor();
    let decided = door.decide_reading(&plan, &inputs, &values, vec![rest]);
    match decided.run.state.get(rest) {
        Some(BackendBoundValue::Transport { shape, lanes }) => {
            assert_eq!(*shape, cursor, "a rest travels in the binary cursor shape");
            assert_eq!(lanes.len(), 2, "a cursor is a source and a position");
            assert_eq!(lanes[1].as_i64(), Some(8), "the rest starts after the first byte");
        }
        other => panic!("a matched rest is held as a cursor, not {other:?}"),
    }
    assert_eq!(bitstring_allocs(door.proc()), allocs, "holding a rest builds no binary");
}

/// Asking for a rest whole leaves the cursor in its slot, so a later bit
/// question reads from its position, and a rest asked whole twice is built
/// once.
#[test]
fn a_rest_asked_whole_stays_a_cursor_and_is_built_once() {
    let plan = one_input_plan(vec![Pattern::Bitstring(vec![byte_field("first"), rest_field("rest")])]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    let inputs = [Some(BackendBoundValue::Runtime(bitstring_value(door.proc(), b"abcd")))];
    let rest = *bitstring_field_subjects(&plan)
        .last()
        .expect("the shape names the rest");
    let mut decided = door.decide_reading(&plan, &inputs, &values, vec![rest]);
    let proc = decided.run.proc();
    let allocs = bitstring_allocs(proc);
    let first = decided.subject_word(rest).expect("the rest is built whole");
    let second = decided.subject_word(rest).expect("the rest is asked whole again");
    assert_eq!(
        bitstring_allocs(proc) - allocs,
        1,
        "two whole reads of one rest build one binary"
    );
    assert_eq!(
        first.as_ref_word(proc).expect("a binary"),
        second.as_ref_word(proc).expect("a binary"),
        "both reads are the one binary"
    );
    assert!(
        matches!(decided.run.state.get(rest), Some(BackendBoundValue::Transport { .. })),
        "the slot still holds the cursor"
    );
}

/// A rest a failed branch matched goes with the branch, as every slot does.
#[test]
fn a_matched_rest_is_cleared_with_its_branch() {
    let plan = one_input_plan(vec![
        Pattern::Bitstring(vec![byte_field("first"), byte_field("second"), rest_field("rest")]),
        Pattern::Var(Var::user("other")),
    ]);
    let mut door = Door::new();
    let values = DispatchValues::default();
    let inputs = [Some(BackendBoundValue::Runtime(bitstring_value(door.proc(), b"a")))];
    let rest = *bitstring_field_subjects(&plan)
        .last()
        .expect("the shape names the rest");
    let decided = door.decide_reading(&plan, &inputs, &values, vec![rest]);
    assert!(
        decided.run.state.get(rest).is_none(),
        "the shape failed, so the rest it matched is gone"
    );
}

/// A prepared binary key no test reads is never built.
///
/// The key of a map pattern is a copy onto the process heap, and the arm
/// that wins here is decided before the map pattern is ever asked, so the
/// copy is never made.
#[test]
fn a_prepared_binary_key_no_test_reads_is_never_built() {
    let plan = one_input_plan(vec![
        Pattern::Tuple(vec![Spanned::dummy(Pattern::Int(1))]),
        binary_key_pattern("key", "value"),
        Pattern::Var(Var::user("other")),
    ]);
    assert_eq!(plan.prepared_keys.len(), 1, "the map pattern prepares its binary key");
    let mut door = Door::new();
    let single = door.int_lane_tuple(1);
    let proc = door.proc();
    let inputs = [Some(BackendBoundValue::Transport {
        shape: single,
        lanes: vec![AnyValue::Int(1)],
    })];
    let before = bitstring_allocs(proc);
    let values = dispatch_values(proc, &door.transport, &plan, DispatchSource::Inputs(&inputs))
        .expect("the plan's operands are built");
    let decided = door
        .decide(&plan, &inputs, &values)
        .expect("the plan decides")
        .expect("the tuple arm matches");
    assert_eq!(plan.body_id(decided.outcome()), 0, "the tuple arm answers first");
    assert_eq!(
        bitstring_allocs(proc) - before,
        0,
        "a key no question reaches costs the process nothing"
    );
    let PreparedValues::Constants(cells) = &values.prepared else {
        panic!("an entry plan builds its own prepared keys");
    };
    assert!(cells[0].get().is_none(), "the key's cell is still empty");
}

/// A prepared binary key two tests read is built once.
///
/// Both inputs are asked for the same key, one too long to be read-only data.
/// The first question that reads it builds the one copy the run has, and the
/// second reads that copy.
#[test]
fn a_prepared_binary_key_two_tests_read_is_built_once() {
    let key = "k".repeat(fz_runtime::heap::SHARED_BIN_THRESHOLD_BYTES + 1);
    let plan = plan_over_inputs(
        2,
        vec![vec![
            binary_key_pattern(&key, "left"),
            binary_key_pattern(&key, "right"),
        ]],
    );
    assert_eq!(
        plan.prepared_keys.len(),
        1,
        "one constant, however many questions ask it"
    );
    let mut door = Door::new();
    let proc = door.proc();
    let map = map_with_binary_key(proc, &key, 42);
    let inputs = [
        Some(BackendBoundValue::Runtime(map)),
        Some(BackendBoundValue::Runtime(map)),
    ];
    let before = binref_allocs(proc);
    let values = dispatch_values(proc, &door.transport, &plan, DispatchSource::Inputs(&inputs))
        .expect("the plan's operands are built");
    let decided = door
        .decide(&plan, &inputs, &values)
        .expect("the plan decides")
        .expect("both maps hold the key");
    assert_eq!(plan.body_id(decided.outcome()), 0, "the only arm matches");
    assert_eq!(
        binref_allocs(proc) - before,
        1,
        "two questions over one constant are one copy"
    );
}

#[test]
fn repeated_dispatch_reads_a_types_descriptor_only_to_prepare_its_first_test() {
    let mut door = Door::new();
    let ty = door.world.types_mut().int();
    let plan = one_input_plan(vec![Pattern::Var(Var::user("x"))]);
    let subject = input_subject(&plan, 0);
    let values = DispatchValues::default();
    let mut check = |value| {
        let inputs = [Some(BackendBoundValue::Runtime(value))];
        let mut decision = Dispatch::new(
            &mut door.runtime,
            door.world.types(),
            &door.program,
            &door.module,
            &plan,
            values.over(&door.transport, &inputs),
        );
        let matched = decision
            .region_hit(subject, &Region::Type(ty), &EdgeEvidence::default())
            .unwrap();
        (matched, door.world.types().descr_reads())
    };
    let (accepted, prepared) = check(AnyValue::Int(17));
    assert!(accepted);
    let (rejected, repeated) = check(AnyValue::EmptyList);
    assert!(!rejected);
    assert_eq!(
        repeated, prepared,
        "the same type test on a different value is already prepared"
    );
}
