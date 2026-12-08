use crate::fast_hash::HashMap;

use super::identity::{FunctionMap, ModuleId, RootEntry, RootKind, RootMap};
use super::{AbiValueRepr, ActivationKey, ExecutableKey, ExecutableNeed, FunctionId, RootId, Types};
use crate::compiler2::artifact::{
    BackendCallableReturn, BackendExecutable, BackendProgram, BackendReturnLayout, BackendSemanticInputLayout,
    BackendValueLayout, EffectSummary, NativeBody, NativeBodyOrigin, NativeCallableBoundary, NativeCallableBoundaryId,
    NativeConstructionMember, NativeEntryAbi, NativeExecutableEntry, NativeProgram, TransportLayouts,
    indirect_callee_only_vars, same_physical_layout,
};
use crate::compiler2::pull::TransportCarrier;
use crate::compiler2::transport::{
    BoundaryId, CallableId, ExecutableSymbol, LaneDescr, LaneId, ShapeDescr, ShapeId, TransportClass, TransportLayout,
    TransportPosition, TransportStore,
};
use crate::compiler2::types::Ty;
use crate::dispatch_matrix::OutcomeId;
use crate::dispatch_matrix::pattern::{PatternRow, SourcePatternRows, pattern_dispatch_from_source};
use crate::fz_ir::{
    Block, BlockId, CallsiteIdent, ExternAbi, ExternDecl, ExternId, ExternMarshalSite, ExternTy, FnBuilder, FnCategory,
    FnId, FnIr, Module, Prim, Term, Var,
};
use crate::source::Span;

fn stub_activation_key(_types: &mut Types, input: Vec<super::types::Ty>) -> (RootId, FunctionId, ActivationKey) {
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "main", 0);
    let mut roots = RootMap::new();
    let root = roots.define(RootEntry {
        function,
        input: input.clone(),
        need: ExecutableNeed::Value,
        kind: RootKind::Runtime,
    });
    let activation = ActivationKey::from_inputs(root, function, &input, _types);
    (root, function, activation)
}

struct TestTransportShapes {
    transport: TransportStore,
}
#[test]
#[should_panic(expected = "duplicate backend executable identity")]
fn backend_program_rejects_duplicate_member_identities() {
    let mut world = super::World::new();
    let int = world.types_mut().int();
    let shape = world.intern_shape(ShapeDescr::Nothing);
    let (_, _, activation) = stub_activation_key(world.types_mut(), Vec::new());
    let key = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };
    let member = std::rc::Rc::new(BackendExecutable::for_test(key.clone(), int, shape));
    BackendProgram::new(
        key,
        Vec::new(),
        Default::default(),
        vec![member.clone(), member],
        Vec::new(),
        world.types(),
    );
}

#[test]
#[should_panic(expected = "backend entry must belong to its program")]
fn backend_program_rejects_an_entry_outside_its_inventory() {
    let mut types = Types::new();
    let (_, _, activation) = stub_activation_key(&mut types, Vec::new());
    let key = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };
    BackendProgram::new(key, Vec::new(), Default::default(), Vec::new(), Vec::new(), &types);
}

#[test]
#[should_panic(expected = "duplicate backend construction identity")]
fn backend_program_rejects_duplicate_construction_owners() {
    let mut world = super::World::new();
    let int = world.types_mut().int();
    let shape = world.intern_shape(ShapeDescr::Nothing);
    let (_, _, activation) = stub_activation_key(world.types_mut(), Vec::new());
    let key = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };
    let member = std::rc::Rc::new(BackendExecutable::for_test(key.clone(), int, shape));
    let wrapper = std::rc::Rc::new(super::artifact::BackendConstructionWrapper {
        denotation: key.activation.function.denotation(),
        source_origin: std::sync::Arc::new(fz_runtime::function_denotation::FunctionDenotation::named(
            None,
            "test".into(),
            0,
        )),
        identity: super::transport::TransportPosition::Value {
            executable: member.abi.transport.executable.clone(),
            value: super::ValueId::from_u32(0),
        },
        callable: CallableId::for_test(0),
        captures: Box::default(),
        call_arity: 0,
        return_form: BackendCallableReturn::Absent,
        members: Box::default(),
        selection: None,
    });
    BackendProgram::new(
        key,
        Vec::new(),
        Default::default(),
        vec![member],
        vec![wrapper.clone(), wrapper],
        world.types(),
    );
}

impl TestTransportShapes {
    fn new(types: &mut Types) -> Self {
        Self {
            transport: TransportStore::new(types),
        }
    }

    fn scalar_shape(&mut self, ty: Ty) -> (ShapeId, LaneId) {
        let lane = self.transport.interners_mut().intern_lane(LaneDescr {
            ty,
            class: TransportClass::Value,
        });
        let shape = self.transport.interners_mut().intern_shape(ShapeDescr::Lane(lane));
        (shape, lane)
    }
}

#[test]
fn compiler2_native_program_contract_test_shapes_use_one_interner() {
    let mut types = Types::new();
    let int = types.int();
    let float = types.float();
    let mut shapes = TestTransportShapes::new(&mut types);
    let (int_shape, _) = shapes.scalar_shape(int);
    let (float_shape, _) = shapes.scalar_shape(float);

    assert_ne!(
        int_shape, float_shape,
        "contract fixtures must allocate transport ids from one interner; fresh stores can assign the same ShapeId to different descriptors",
    );
}

#[test]
fn executable_dispatch_routes_dense_outcomes_to_sparse_source_bodies() {
    let plan = pattern_dispatch_from_source::<Ty>(SourcePatternRows::lexical(
        1,
        vec![
            PatternRow {
                patterns: vec![crate::ast::Spanned::dummy(crate::ast::Pattern::Atom("first".into()))],
                preconditions: Vec::new(),
                guard: None,
                body_id: 10,
            },
            PatternRow {
                patterns: vec![crate::ast::Spanned::dummy(crate::ast::Pattern::Wildcard)],
                preconditions: Vec::new(),
                guard: None,
                body_id: 30,
            },
        ],
    ))
    .expect("strictly increasing source body ids are valid");
    let dispatch = super::ExecutableDispatch::new(std::rc::Rc::new(plan), vec![10, 30]);

    assert_eq!(dispatch.clause_index(OutcomeId(0)), Some(0));
    assert_eq!(dispatch.clause_index(OutcomeId(1)), Some(1));
    assert_eq!(dispatch.clause_index(OutcomeId(2)), None);
}

#[test]
fn compiler2_native_program_contract_keeps_codegen_facts_on_body_records() {
    let mut types = Types::new();
    let int = types.int();
    let (_root, _, activation) = stub_activation_key(&mut types, vec![int]);
    let mut shapes = TestTransportShapes::new(&mut types);
    let (return_shape, _) = shapes.scalar_shape(int);
    let executable = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };
    let entry_fn = FnId(0);
    let identity_fn = FnId(1);
    let wrapper_fn = FnId(2);

    let mut module = Module::default();
    module.fns.push(FnIr {
        id: entry_fn,
        name: "main".to_string(),
        blocks: vec![Block {
            id: BlockId(0),
            params: vec![Var(0)],
            stmts: Vec::new(),
            terminator: Term::Return(Var(0)),
        }],
        entry: BlockId(0),
        category: FnCategory::User,
        owner_module: String::new(),
        ignored_entry_params: vec![false],
        physical_entry_params: Vec::new(),
    });
    module.fn_idx.insert(entry_fn, 0);

    let marshals = HashMap::from_iter([(
        ExternMarshalSite {
            block: BlockId(0),
            stmt_idx: 0,
            arg_idx: 0,
        },
        ExternTy::I64,
    )]);
    let program = NativeProgram {
        entry: entry_fn,
        module,
        executable_entries: vec![NativeExecutableEntry {
            key: executable.clone(),
            fn_id: entry_fn,
        }],
        bodies: vec![NativeBody {
            fn_id: entry_fn,
            origin: NativeBodyOrigin::Executable(executable.clone()),
            entry_abi: NativeEntryAbi::Direct,
            param_reprs: vec![AbiValueRepr::RawInt],
            return_ty: int,
            return_reprs: vec![AbiValueRepr::RawInt],
            block_param_reprs: HashMap::default(),
            value_types: HashMap::from_iter([(Var(0), int)]),
            extern_marshals: marshals.clone(),
            effects: EffectSummary::default(),
            frame: None,
        }],
        callable_boundaries: vec![NativeCallableBoundary {
            denotation: fz_runtime::any_value::ClosureDenotationId::user(0),
            source_origin: std::sync::Arc::new(fz_runtime::function_denotation::FunctionDenotation::named(
                None,
                "test".into(),
                0,
            )),
            id: NativeCallableBoundaryId(0),
            identity_fn,
            callable: CallableId::for_test(0),
            shape: None,
            wrapper_fn,
            captures: Box::default(),
            capture_reprs: Box::default(),
            call_arity: 1,
            return_form: BackendCallableReturn::Stored,
            task_halt_repr: None,
            members: Box::new([NativeConstructionMember {
                boundary: BoundaryId::for_test(0),
                target_fn: entry_fn,
                target: executable.clone(),
                surface_inputs: Box::new([int]),
                capture_semantic_inputs: Box::default(),
                surface_semantic_inputs: Box::new([0]),
                target_inputs: Box::new([BackendSemanticInputLayout {
                    semantic_index: 0,
                    layout: BackendValueLayout {
                        structural: return_shape,
                        carrier: TransportCarrier::Absent,
                        tys: Box::new([int]),
                        reprs: Box::new([AbiValueRepr::RawInt]),
                    },
                }]),
                target_return: BackendReturnLayout {
                    layout: BackendValueLayout {
                        structural: return_shape,
                        carrier: TransportCarrier::Absent,
                        tys: Box::new([int]),
                        reprs: Box::new([AbiValueRepr::RawInt]),
                    },
                    diverges: false,
                },
            }]),
            selection: None,
        }],
    };

    assert_eq!(
        program.entry, entry_fn,
        "the native handoff should name one CPS/native entry body"
    );
    assert_eq!(
        program.executable_fn(&executable),
        Some(entry_fn),
        "the native handoff should preserve the semantic executable to physical entry mapping",
    );
    assert_eq!(
        program.bodies[0].origin,
        NativeBodyOrigin::Executable(executable.clone()),
        "the body contract should keep executable identity on the body record instead of an external planner shell",
    );
    assert_eq!(
        program.bodies[0].entry_abi,
        NativeEntryAbi::Direct,
        "the body contract should say whether a body is a direct entry or a continuation entry",
    );
    assert_eq!(
        program.bodies[0].extern_marshals, marshals,
        "the body contract should carry concrete extern marshal classes inline for native codegen",
    );
    assert_eq!(
        program.callable_boundaries[0].identity_fn, identity_fn,
        "callable boundaries should carry a callable identity for closure construction sites",
    );
    assert_eq!(
        program.callable_boundaries[0].members[0].target, executable,
        "callable boundary members should name the executable they adapt",
    );

    let mut single_entry_program = program;
    assert_eq!(
        single_entry_program.deduplicate_equivalent_sibling_graphs(),
        super::artifact::NativeGraphSharingWork::default(),
        "a program with no sibling semantic entries has no graph-sharing candidate and must do no ownership-index work",
    );
}

#[test]
fn compiler2_native_program_contract_maps_old_native_inputs_to_local_facts() {
    let mut types = Types::new();
    let int = types.int();
    let (_, _, activation) = stub_activation_key(&mut types, vec![int]);
    let mut shapes = TestTransportShapes::new(&mut types);
    let (return_shape, _) = shapes.scalar_shape(int);
    let executable = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };
    let entry_fn = FnId(0);
    let cont_fn = FnId(1);
    let identity_fn = FnId(2);
    let wrapper_fn = FnId(3);

    let mut module = Module::default();
    module.externs.push(ExternDecl {
        id: ExternId(0),
        symbol: "open".to_string(),
        params: vec![ExternTy::CString, ExternTy::I64],
        variadic: true,
        ret: crate::fz_ir::ExternReturn::Scalar(ExternTy::I64),
        abi: ExternAbi::C,
    });
    module.extern_idx.insert(ExternId(0), 0);
    module.fns.push(FnIr {
        id: entry_fn,
        name: "main".to_string(),
        blocks: vec![Block {
            id: BlockId(0),
            params: vec![Var(0)],
            stmts: Vec::new(),
            terminator: Term::Return(Var(0)),
        }],
        entry: BlockId(0),
        category: FnCategory::User,
        owner_module: String::new(),
        ignored_entry_params: vec![false],
        physical_entry_params: Vec::new(),
    });
    module.fn_idx.insert(entry_fn, 0);
    module.fns.push(FnIr {
        id: cont_fn,
        name: "main__k0".to_string(),
        blocks: vec![Block {
            id: BlockId(0),
            params: vec![Var(1)],
            stmts: Vec::new(),
            terminator: Term::Return(Var(1)),
        }],
        entry: BlockId(0),
        category: FnCategory::CpsCont,
        owner_module: String::new(),
        ignored_entry_params: vec![false],
        physical_entry_params: Vec::new(),
    });
    module.fn_idx.insert(cont_fn, 1);

    let extern_site = ExternMarshalSite {
        block: BlockId(0),
        stmt_idx: 0,
        arg_idx: 0,
    };
    let program = NativeProgram {
        entry: entry_fn,
        module,
        executable_entries: vec![NativeExecutableEntry {
            key: executable.clone(),
            fn_id: entry_fn,
        }],
        bodies: vec![
            NativeBody {
                fn_id: entry_fn,
                origin: NativeBodyOrigin::Executable(executable.clone()),
                entry_abi: NativeEntryAbi::Direct,
                param_reprs: vec![AbiValueRepr::RawInt],
                return_ty: int,
                return_reprs: vec![AbiValueRepr::RawInt],
                block_param_reprs: HashMap::default(),
                value_types: HashMap::from_iter([(Var(0), int)]),
                extern_marshals: HashMap::from_iter([(extern_site, ExternTy::CString)]),
                effects: EffectSummary::default(),
                frame: None,
            },
            NativeBody {
                fn_id: cont_fn,
                origin: NativeBodyOrigin::Continuation { owner: entry_fn },
                entry_abi: NativeEntryAbi::Continuation { extra_params: 1 },
                param_reprs: vec![AbiValueRepr::ValueRef],
                return_ty: int,
                return_reprs: vec![AbiValueRepr::ValueRef],
                block_param_reprs: HashMap::default(),
                value_types: HashMap::from_iter([(Var(1), int)]),
                extern_marshals: HashMap::default(),
                effects: EffectSummary::default(),
                frame: None,
            },
        ],
        callable_boundaries: vec![NativeCallableBoundary {
            denotation: fz_runtime::any_value::ClosureDenotationId::user(0),
            source_origin: std::sync::Arc::new(fz_runtime::function_denotation::FunctionDenotation::named(
                None,
                "test".into(),
                0,
            )),
            id: NativeCallableBoundaryId(0),
            identity_fn,
            callable: CallableId::for_test(0),
            shape: None,
            wrapper_fn,
            captures: Box::default(),
            capture_reprs: Box::default(),
            call_arity: 1,
            return_form: BackendCallableReturn::Stored,
            task_halt_repr: None,
            members: Box::new([NativeConstructionMember {
                boundary: BoundaryId::for_test(0),
                target_fn: entry_fn,
                target: executable.clone(),
                surface_inputs: Box::new([int]),
                capture_semantic_inputs: Box::default(),
                surface_semantic_inputs: Box::new([0]),
                target_inputs: Box::new([BackendSemanticInputLayout {
                    semantic_index: 0,
                    layout: BackendValueLayout {
                        structural: return_shape,
                        carrier: TransportCarrier::Absent,
                        tys: Box::new([int]),
                        reprs: Box::new([AbiValueRepr::RawInt]),
                    },
                }]),
                target_return: BackendReturnLayout {
                    layout: BackendValueLayout {
                        structural: return_shape,
                        carrier: TransportCarrier::Absent,
                        tys: Box::new([int]),
                        reprs: Box::new([AbiValueRepr::RawInt]),
                    },
                    diverges: false,
                },
            }]),
            selection: None,
        }],
    };

    assert_eq!(
        program.entry, entry_fn,
        "native codegen should read the root entry directly from NativeProgram instead of SpecRegistry or reachable-spec tables",
    );
    assert_eq!(
        program.module.fns.len(),
        2,
        "native codegen should read the prepared CPS/native body inventory directly from NativeProgram.module instead of a rebuilt prepared Module shell",
    );
    assert_eq!(
        program.bodies[0].return_ty, int,
        "native codegen should read effective return types from NativeBody.return_ty instead of ModulePlan.effective_returns",
    );
    assert_eq!(
        program.bodies[0].return_reprs,
        vec![AbiValueRepr::RawInt],
        "native codegen should read return lane reprs from NativeBody instead of re-deriving them through planner state",
    );
    assert_eq!(
        program.bodies[0].value_types.get(&Var(0)),
        Some(&int),
        "native codegen should read per-value type answers from NativeBody.value_types instead of SpecPlan.vars",
    );
    assert_eq!(
        program.callable_boundaries[0].members[0].target, executable,
        "native codegen should read callable-member inventory from NativeProgram.callable_boundaries",
    );
    assert_eq!(
        program.module.externs[0].symbol, "open",
        "native codegen should read extern declarations from NativeProgram.module instead of a rebuilt prepared Module input",
    );
    assert_eq!(
        program.bodies[0].extern_marshals.get(&extern_site),
        Some(&ExternTy::CString),
        "native codegen should read concrete extern wire classes from NativeBody.extern_marshals instead of AbiFacts or planner recomputation",
    );
    assert_eq!(
        program.bodies[1].entry_abi,
        NativeEntryAbi::Continuation { extra_params: 1 },
        "native codegen should classify continuation entries from NativeBody.entry_abi instead of cont_fns or cont_extras_count side tables",
    );
    assert_eq!(
        program.bodies[1].origin,
        NativeBodyOrigin::Continuation { owner: entry_fn },
        "native codegen should recover helper ownership from NativeBody.origin instead of planner reachability metadata",
    );
}

#[test]
fn compiler2_native_program_contract_uses_native_body_extern_marshals_as_authority() {
    let mut types = Types::new();
    let int = types.int();
    let (_, _, stub_activation) = stub_activation_key(&mut types, vec![int]);
    let executable = ExecutableKey {
        activation: stub_activation,
        need: ExecutableNeed::Value,
    };
    let entry_fn = FnId(0);

    let mut module = Module::default();
    module.externs.push(ExternDecl {
        id: ExternId(0),
        symbol: "puts".to_string(),
        params: vec![ExternTy::CString],
        variadic: false,
        ret: crate::fz_ir::ExternReturn::Scalar(ExternTy::I64),
        abi: ExternAbi::C,
    });
    module.extern_idx.insert(ExternId(0), 0);
    module.fns.push(FnIr {
        id: entry_fn,
        name: "main".to_string(),
        blocks: vec![Block {
            id: BlockId(0),
            params: vec![Var(0)],
            stmts: Vec::new(),
            terminator: Term::Return(Var(0)),
        }],
        entry: BlockId(0),
        category: FnCategory::User,
        owner_module: String::new(),
        ignored_entry_params: vec![false],
        physical_entry_params: Vec::new(),
    });
    module.fn_idx.insert(entry_fn, 0);

    let marshal_site = ExternMarshalSite {
        block: BlockId(0),
        stmt_idx: 0,
        arg_idx: 0,
    };
    let program = NativeProgram {
        entry: entry_fn,
        module,
        executable_entries: vec![NativeExecutableEntry {
            key: executable.clone(),
            fn_id: entry_fn,
        }],
        bodies: vec![NativeBody {
            fn_id: entry_fn,
            origin: NativeBodyOrigin::Executable(executable),
            entry_abi: NativeEntryAbi::Direct,
            param_reprs: vec![AbiValueRepr::RawInt],
            return_ty: int,
            return_reprs: vec![AbiValueRepr::RawInt],
            block_param_reprs: HashMap::default(),
            value_types: HashMap::from_iter([(Var(0), int)]),
            extern_marshals: HashMap::from_iter([(marshal_site, ExternTy::CString)]),
            effects: EffectSummary::default(),
            frame: None,
        }],
        callable_boundaries: Vec::new(),
    };

    assert_eq!(
        program.bodies[0].extern_marshals.get(&marshal_site),
        Some(&ExternTy::CString),
        "compiler2-native codegen must treat NativeBody.extern_marshals as authority",
    );
}

fn input_layouts(count: usize) -> (TransportLayouts, impl Fn(usize) -> TransportPosition) {
    let mut world = super::World::new();
    let (_, _, activation) = stub_activation_key(world.types_mut(), Vec::new());
    let symbol = ExecutableSymbol::new(&ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    });
    let shape = world.intern_shape(ShapeDescr::Nothing);
    let position = move |semantic_index| TransportPosition::ExecutableInput {
        executable: symbol.clone(),
        semantic_index,
    };
    let layouts = (0..count)
        .map(|index| (position(index), TransportLayout::structural(shape)))
        .collect();
    (layouts, position)
}

#[test]
fn a_position_is_found_by_key_and_positions_keep_collection_order() {
    let (layouts, position) = input_layouts(3);

    assert!(layouts.layout_at(&position(2)).is_some());
    assert_eq!(layouts.layout_at(&position(3)), None);
    assert_eq!(
        layouts.positions().cloned().collect::<Vec<_>>(),
        vec![position(0), position(1), position(2)]
    );
}

/// A value that can be a number alongside another kind travels as a stored
/// word and its kind; a type that no number inhabits travels as one boxed
/// word; a pure integer, float or atom keeps its raw lane.
#[test]
fn a_type_that_admits_a_number_beside_another_kind_is_stored() {
    let mut world = super::World::new();
    let (int, float, atom, nil, any) = {
        let types = world.types_mut();
        (types.int(), types.float(), types.atom(), types.nil(), types.any())
    };
    let (int_or_atom, int_or_nil, float_or_int) = {
        let types = world.types_mut();
        (types.union(int, atom), types.union(int, nil), types.union(float, int))
    };
    for (name, ty) in [
        ("int|atom", int_or_atom),
        ("int|nil", int_or_nil),
        ("float|int", float_or_int),
        ("any", any),
    ] {
        assert_eq!(AbiValueRepr::for_ty(&mut world, ty), AbiValueRepr::Stored, "{name}");
    }
    let (tuple, list) = {
        let types = world.types_mut();
        let tuple = types.tuple(&[int]);
        (tuple, types.list(int))
    };
    for (name, ty) in [("a tuple of an int", tuple), ("a list of ints", list)] {
        assert_eq!(AbiValueRepr::for_ty(&mut world, ty), AbiValueRepr::ValueRef, "{name}");
    }
    let tuple_or_list = world.types_mut().union(tuple, list);
    assert_eq!(
        AbiValueRepr::for_ty(&mut world, tuple_or_list),
        AbiValueRepr::ValueRef,
        "a union of two boxed types admits no number"
    );
    for (name, ty, repr) in [
        ("int", int, AbiValueRepr::RawInt),
        ("float", float, AbiValueRepr::RawF64),
        ("atom", atom, AbiValueRepr::RawAtom),
    ] {
        assert_eq!(AbiValueRepr::for_ty(&mut world, ty), repr, "{name}");
    }
}

/// A function whose entry forwards its one parameter, by `Goto`, to a block
/// parameter that is called as a closure; `also_used_as_value` makes the block
/// parameter an ordinary typed value as well. Answers (forwarded, parameter).
fn forwarded_callee_function(also_used_as_value: bool) -> (FnIr, Var, Var) {
    let mut b = FnBuilder::new(FnId(0), "forwards_its_callee");
    let forwarded = b.fresh_var();
    let callee = b.fresh_var();
    let entry = b.block(vec![forwarded]);
    let called = b.block(vec![callee]);
    b.set_terminator(entry, Term::Goto(called, vec![forwarded]));
    if also_used_as_value {
        b.let_(called, Prim::Share(callee));
    }
    b.set_terminator(
        called,
        Term::TailCallClosure {
            ident: CallsiteIdent::from_source(Span::DUMMY),
            closure: callee,
            args: Vec::new(),
            check: crate::fz_ir::CalleeCheck::KindAndArity,
        },
    );
    (b.build(), forwarded, callee)
}

/// A value that only reaches a closure call by being forwarded to the block
/// parameter that is called has no type-directed use of its own: it is as
/// callee-only as that parameter.
#[test]
fn a_var_forwarded_only_to_a_callee_word_is_callee_only() {
    let (function, forwarded, callee) = forwarded_callee_function(false);
    let opaque = indirect_callee_only_vars(&function);
    assert!(opaque.contains(&callee), "the called block parameter");
    assert!(opaque.contains(&forwarded), "what is forwarded to it");
}

/// Forwarding to a block parameter that is also read as a value does not
/// make the forwarded var callee-only: the parameter's type is consulted.
#[test]
fn a_var_forwarded_to_a_block_param_also_used_as_a_value_is_not_callee_only() {
    let (function, forwarded, callee) = forwarded_callee_function(true);
    let opaque = indirect_callee_only_vars(&function);
    assert!(!opaque.contains(&callee), "the parameter is used as a value");
    assert!(!opaque.contains(&forwarded), "so what is forwarded to it is typed");
}

/// Two layouts that differ only in the types their lanes are named for are the
/// same physical layout; any difference in the tree of tuples and unions, in
/// the carrier, or in what a lane travels as, is a different one.
mod physical_layout_equality {
    use super::super::{LaneVariant, World};
    use super::{LaneDescr, ShapeDescr, TransportCarrier, TransportClass, TransportLayout, same_physical_layout};
    use crate::compiler2::types::Ty;

    fn lane_of(world: &mut World, ty: Ty) -> TransportLayout {
        let lane = world.intern_lane(LaneDescr {
            ty,
            class: TransportClass::Value,
        });
        TransportLayout::structural(world.intern_shape(ShapeDescr::Lane(lane)))
    }

    fn tuple_of(world: &mut World, fields: &[TransportLayout]) -> TransportLayout {
        TransportLayout::structural(world.intern_shape(ShapeDescr::Tuple(fields.into())))
    }

    fn union_of(world: &mut World, variants: &[(&str, usize)], fields: &[TransportLayout]) -> TransportLayout {
        let variants = variants
            .iter()
            .map(|(tag, arity)| LaneVariant {
                tag: (*tag).to_string(),
                arity: *arity,
            })
            .collect();
        TransportLayout::structural(world.intern_shape(ShapeDescr::Union {
            fields: fields.into(),
            variants,
        }))
    }

    struct Tys {
        ok: Ty,
        ok_or_error: Ty,
        binary: Ty,
        binary_or_tuple: Ty,
        int: Ty,
        float: Ty,
    }

    fn tys(world: &mut World) -> Tys {
        let types = world.types_mut();
        let (ok, error, binary, int, float) = (
            types.atom_lit("ok"),
            types.atom_lit("error"),
            types.str_t(),
            types.int(),
            types.float(),
        );
        let pair = types.tuple(&[int, int]);
        Tys {
            ok,
            ok_or_error: types.union(ok, error),
            binary,
            binary_or_tuple: types.union(binary, pair),
            int,
            float,
        }
    }

    #[test]
    fn layouts_whose_lanes_differ_only_in_type_are_the_same() {
        let mut world = World::new();
        let t = tys(&mut world);
        let narrow = {
            let (tag, body) = (lane_of(&mut world, t.ok), lane_of(&mut world, t.binary));
            tuple_of(&mut world, &[tag, body])
        };
        let wide = {
            let (tag, body) = (
                lane_of(&mut world, t.ok_or_error),
                lane_of(&mut world, t.binary_or_tuple),
            );
            tuple_of(&mut world, &[tag, body])
        };
        assert_ne!(narrow, wide, "the interned shapes are different identities");
        assert!(same_physical_layout(&mut world, narrow, wide));
        assert!(same_physical_layout(&mut world, wide, narrow));

        let variants = [("ok", 2), ("error", 1)];
        let narrow_union = {
            let (tag, field) = (lane_of(&mut world, t.ok), lane_of(&mut world, t.binary));
            union_of(&mut world, &variants, &[tag, field])
        };
        let wide_union = {
            let (tag, field) = (
                lane_of(&mut world, t.ok_or_error),
                lane_of(&mut world, t.binary_or_tuple),
            );
            union_of(&mut world, &variants, &[tag, field])
        };
        assert!(same_physical_layout(&mut world, narrow_union, wide_union));

        let carried = |world: &mut World, ty| {
            let lane = world.intern_lane(LaneDescr {
                ty,
                class: TransportClass::Value,
            });
            TransportLayout {
                structural: narrow.structural,
                carrier: TransportCarrier::ValueRef(lane),
            }
        };
        let (narrow_carried, wide_carried) = (carried(&mut world, t.binary), carried(&mut world, t.binary_or_tuple));
        assert!(same_physical_layout(&mut world, narrow_carried, wide_carried));
    }

    #[test]
    fn layouts_that_travel_differently_are_different() {
        let mut world = World::new();
        let t = tys(&mut world);
        let (tag, body, number, real) = (
            lane_of(&mut world, t.ok),
            lane_of(&mut world, t.binary),
            lane_of(&mut world, t.int),
            lane_of(&mut world, t.float),
        );
        let base = tuple_of(&mut world, &[tag, body]);

        let other_repr = tuple_of(&mut world, &[tag, number]);
        assert!(
            !same_physical_layout(&mut world, base, other_repr),
            "a boxed lane against a raw int"
        );
        let (ints, floats) = (tuple_of(&mut world, &[number]), tuple_of(&mut world, &[real]));
        assert!(
            !same_physical_layout(&mut world, ints, floats),
            "a raw int against a raw float"
        );

        let longer = tuple_of(&mut world, &[tag, body, body]);
        assert!(!same_physical_layout(&mut world, base, longer), "a field more");

        let carried = TransportLayout {
            structural: base.structural,
            carrier: TransportCarrier::ValueRef(world.intern_lane(LaneDescr {
                ty: t.binary,
                class: TransportClass::Value,
            })),
        };
        assert!(
            !same_physical_layout(&mut world, base, carried),
            "lanes against one boxed word"
        );

        let nothing = TransportLayout::structural(world.intern_shape(ShapeDescr::Nothing));
        assert!(
            !same_physical_layout(&mut world, nothing, tag),
            "no lanes against a lane"
        );

        let union = |world: &mut World, variants: &[(&str, usize)]| union_of(world, variants, &[tag, body]);
        let (ok_error, error_ok, ok_only, ok_wider) = (
            union(&mut world, &[("ok", 2), ("error", 1)]),
            union(&mut world, &[("error", 1), ("ok", 2)]),
            union(&mut world, &[("ok", 2)]),
            union(&mut world, &[("ok", 3), ("error", 1)]),
        );
        assert!(
            !same_physical_layout(&mut world, ok_error, error_ok),
            "the same variants in another order"
        );
        assert!(!same_physical_layout(&mut world, ok_error, ok_only), "a variant fewer");
        assert!(
            !same_physical_layout(&mut world, ok_error, ok_wider),
            "a variant of another arity"
        );
        assert!(
            !same_physical_layout(&mut world, ok_error, base),
            "a union against a tuple of its fields"
        );
    }
}

/// Sibling executables of one function, each a single body that tail-calls a
/// closure forwarded through a block parameter. `repr` is the entry
/// parameter's representation and `ty` the type recorded for both variables.
struct SiblingSpec {
    repr: AbiValueRepr,
    ty: Ty,
}

fn sibling_program(types: &mut Types, siblings: &[SiblingSpec]) -> NativeProgram {
    let int = types.int();
    let (_, _, activation) = stub_activation_key(types, vec![int]);
    let mut module = Module::default();
    let mut executable_entries = Vec::new();
    let mut bodies = Vec::new();
    for (index, sibling) in siblings.iter().enumerate() {
        let fn_id = FnId(index as u32);
        let mut function = forwarded_callee_function(false).0;
        function.id = fn_id;
        module.fn_idx.insert(fn_id, module.fns.len());
        module.fns.push(function);
        let key = ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::TupleFields(index),
        };
        executable_entries.push(NativeExecutableEntry {
            key: key.clone(),
            fn_id,
        });
        bodies.push(NativeBody {
            fn_id,
            origin: NativeBodyOrigin::Executable(key),
            entry_abi: NativeEntryAbi::Direct,
            param_reprs: vec![sibling.repr],
            return_ty: int,
            return_reprs: Vec::new(),
            block_param_reprs: HashMap::from_iter([(Var(0), AbiValueRepr::ValueRef), (Var(1), AbiValueRepr::ValueRef)]),
            value_types: HashMap::from_iter([(Var(0), sibling.ty), (Var(1), sibling.ty)]),
            extern_marshals: HashMap::default(),
            effects: EffectSummary::default(),
            frame: None,
        });
    }
    NativeProgram {
        entry: FnId(0),
        module,
        executable_entries,
        bodies,
        callable_boundaries: Vec::new(),
    }
}

fn body_ids(program: &NativeProgram) -> Vec<FnId> {
    program.bodies.iter().map(|body| body.fn_id).collect()
}

#[test]
fn siblings_that_differ_in_a_fact_needing_no_ir_are_told_apart_without_copying_ir() {
    let mut types = Types::new();
    let int = types.int();
    let mut program = sibling_program(
        &mut types,
        &[
            SiblingSpec {
                repr: AbiValueRepr::ValueRef,
                ty: int,
            },
            SiblingSpec {
                repr: AbiValueRepr::RawInt,
                ty: int,
            },
        ],
    );
    let work = program.deduplicate_equivalent_sibling_graphs();
    assert_eq!(
        body_ids(&program),
        [FnId(0), FnId(1)],
        "differing parameter representations are not shared"
    );
    assert_eq!(work.body_comparisons, 1, "the one pair is compared");
    assert_eq!(
        work.body_copies, 0,
        "a fact that differs needs no copy of the right-hand IR"
    );
}

#[test]
fn opaque_variables_are_worked_out_at_most_once_per_body_however_many_pairs_it_is_in() {
    let mut types = Types::new();
    let tys = ["a", "b", "c", "d"].map(|name| types.atom_lit(name));
    let siblings = tys.map(|ty| SiblingSpec {
        repr: AbiValueRepr::ValueRef,
        ty,
    });
    let mut program = sibling_program(&mut types, &siblings);
    let work = program.deduplicate_equivalent_sibling_graphs();
    assert_eq!(
        work.body_comparisons, 3,
        "the first sibling is compared with each of the others"
    );
    assert!(
        work.opaque_var_sets <= siblings.len(),
        "four bodies in three pairs need at most four opaque-variable sets, not two per pair; got {}",
        work.opaque_var_sets,
    );
}

#[test]
fn equal_siblings_are_shared_and_the_first_survives() {
    let mut types = Types::new();
    let int = types.int();
    let spec = || SiblingSpec {
        repr: AbiValueRepr::ValueRef,
        ty: int,
    };
    let mut program = sibling_program(&mut types, &[spec(), spec(), spec()]);
    program.deduplicate_equivalent_sibling_graphs();
    assert_eq!(
        body_ids(&program),
        [FnId(0)],
        "three equal siblings leave one body, the first"
    );
    assert!(
        program.executable_entries.iter().all(|entry| entry.fn_id == FnId(0)),
        "every executable now enters the surviving body",
    );
}
