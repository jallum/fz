//! Unit tests for the transport descriptor vocabulary: the interners for
//! shapes, lanes, callables, and boundaries. Behavioral tests of the
//! product-path transport plan live in `transport_contract_test`.

use super::body::ValueId;
use super::identity::{FunctionMap, ModuleId};
use super::pull::ProductKey;
use super::transport::{
    ActivationSymbol, BoundaryDescr, CallableDescr, ExecutableSymbol, LaneDescr, PhysicalLaneSource, ShapeDescr,
    TransportCarrier, TransportClass, TransportInterners, TransportLayout, TransportPosition, TransportStore,
};
use super::types::Types;
use super::{ActivationKey, CycleSeat, ExecutableKey, ExecutableNeed, RootId, SuppliedSlots};
use fz_engine::SemanticOrd;

const ORDERING_METHODS: [&str; 9] = [
    ".sort(",
    ".sort_unstable(",
    ".sort_by(",
    ".sort_by_key(",
    ".sort_by_cached_key(",
    ".sort_unstable_by(",
    ".sort_unstable_by_key(",
    ".min_by(",
    ".min_by_key(",
];

const PRESENTATION_ORDER_TOKENS: [&str; 11] = [
    "display",
    "TyCanon",
    "format!",
    "format_args!",
    "Debug",
    "debug",
    "canonical_",
    "canon_",
    "render",
    "to_string",
    "stable_sort_key",
];

fn presentation_order_violation(source: &str) -> Option<(&'static str, &str)> {
    ORDERING_METHODS
        .into_iter()
        .flat_map(|method| source.match_indices(method).map(move |(offset, _)| (offset, method)))
        .find_map(|(offset, method)| {
            let open = offset + method.len() - 1;
            let mut depth = 0;
            let end = source[open..]
                .char_indices()
                .find_map(|(relative, character)| match character {
                    '(' => {
                        depth += 1;
                        None
                    }
                    ')' => {
                        depth -= 1;
                        (depth == 0).then_some(open + relative + 1)
                    }
                    _ => None,
                })
                .unwrap_or(source.len());
            let expression = &source[offset..end];
            PRESENTATION_ORDER_TOKENS
                .into_iter()
                .find(|forbidden| expression.contains(forbidden))
                .map(|forbidden| (forbidden, expression))
        })
}

#[test]
fn transport_consumers_share_one_typed_semantic_order() {
    let mut types = Types::new();
    let int = types.int();
    let list = types.list(int);
    let non_empty = types.non_empty_list(int);
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "ordered", 1);
    let root = RootId::for_test(0);
    let keys = [list, non_empty].map(|input| ExecutableKey {
        activation: ActivationKey::from_inputs(root, function, &[input], &mut types),
        need: ExecutableNeed::Value,
    });
    let symbols = keys.each_ref().map(ExecutableSymbol::new);
    let positions = symbols.each_ref().map(|executable| TransportPosition::ExecutableInput {
        executable: executable.clone(),
        semantic_index: 0,
    });

    let key_order = keys[0].semantic_cmp(&keys[1], &types);
    assert_ne!(key_order, std::cmp::Ordering::Equal);
    assert_eq!(symbols[0].semantic_cmp(&symbols[1], &types), key_order);
    assert_eq!(positions[0].semantic_cmp(&positions[1], &types), key_order);
    assert_eq!(
        ProductKey::CallableConstruction(positions[0].clone())
            .semantic_cmp(&ProductKey::CallableConstruction(positions[1].clone()), &types),
        key_order,
        "product publication and transport packaging must delegate to the same position order",
    );
}

#[test]
fn production_activation_order_has_one_typed_nontextual_authority() {
    let transport = include_str!("transport.rs");
    let production_order_owners = [
        include_str!("drive.rs"),
        include_str!("../../crates/fz-engine/src/deps.rs"),
        include_str!("../../crates/fz-engine/src/scheduler.rs"),
        include_str!("pull.rs"),
        include_str!("product_drive.rs"),
        include_str!("semantic.rs"),
        transport,
        include_str!("world.rs"),
        include_str!("dump.rs"),
        include_str!("jobs/artifact.rs"),
        include_str!("jobs/backend.rs"),
        include_str!("jobs/runtime_demand.rs"),
        include_str!("jobs/transport.rs"),
        include_str!("../../crates/fz-types/src/kernel/addressed.rs"),
        include_str!("../../crates/fz-types/src/kernel/mod.rs"),
        include_str!("../../crates/fz-types/src/kernel/order.rs"),
        include_str!("../telemetry/jsonl.rs"),
    ];
    for authority in [
        "impl SemanticOrd<Types> for Job",
        "impl SemanticOrd<Types> for FactKey",
        "impl SemanticOrd<Types> for ExecutableSymbol",
        "impl SemanticOrd<Types> for TransportPosition",
    ] {
        assert_eq!(
            production_order_owners
                .iter()
                .map(|source| source.matches(authority).count())
                .sum::<usize>(),
            1,
            "typed ordering authority must have exactly one production definition: {authority}",
        );
    }
    for forbidden in [
        "StableSortKey",
        "stable_sort_key",
        "canonical_activation_arrow_key",
        "display_with_callable_labels",
        "publish_product_ordered_by",
        "publish_product_ordered",
        "compare_products",
        "compare_executable_keys",
        "compare_transport_positions",
        "compare_product_executable_symbol",
        "cmp_product_transport_position",
    ] {
        assert!(
            production_order_owners.iter().all(|source| !source.contains(forbidden)),
            "superseded production ordering API remains: {forbidden}",
        );
    }

    for source in production_order_owners {
        if let Some((forbidden, expression)) = presentation_order_violation(source) {
            panic!("production ordering expression consults presentation text `{forbidden}`: {expression}");
        }
    }
    for hostile in [
        "items.sort_by_cached_key(|item| format!(\"{item:?}\"));",
        "items.sort_by_key(rendered_activation_key);",
        "items.sort_unstable_by(|left, right| format!(\"{left:?}\").cmp(&format!(\"{right:?}\")));",
        "items.sort_unstable_by_key(display_activation_key);",
        "items.min_by(|left, right| TyCanon::new().cmp(left, right));",
    ] {
        assert!(
            presentation_order_violation(hostile).is_some(),
            "static proof must reject presentation ordering independent of sort syntax: {hostile}",
        );
    }
    assert!(
        presentation_order_violation("items.sort_by(|left, right| left.semantic_cmp(right, types));").is_none(),
        "the static proof must accept the typed semantic relation",
    );
    assert!(
        !include_str!("../../crates/fz-types/src/kernel/mod.rs").contains("fn cmp_tys"),
        "storage-canonical type order must not be exposed as an activation-order API",
    );
}

#[test]
fn transport_shape_interner_hashes_recursive_children_by_id() {
    let mut types = Types::new();
    let int = types.int();
    let mut interners = TransportInterners::default();

    let lane = interners.intern_lane(LaneDescr {
        ty: int,
        class: TransportClass::Value,
    });
    let scalar = interners.intern_shape(ShapeDescr::Lane(lane));
    let scalar_layout = TransportLayout::structural(scalar);
    let tuple = interners.intern_shape(ShapeDescr::Tuple(vec![scalar_layout].into_boxed_slice()));
    let tuple_again = interners.intern_shape(ShapeDescr::Tuple(vec![scalar_layout].into_boxed_slice()));
    let carried_layout = TransportLayout {
        structural: scalar,
        carrier: TransportCarrier::ValueRef(lane),
    };
    let carried_tuple = interners.intern_shape(ShapeDescr::Tuple(vec![carried_layout].into_boxed_slice()));
    let nested = interners.intern_shape(ShapeDescr::Tuple(
        vec![TransportLayout::structural(tuple)].into_boxed_slice(),
    ));

    assert_eq!(lane.as_u32(), 0);
    assert_eq!(scalar.as_u32(), 0);
    assert_eq!(tuple, tuple_again);
    assert_ne!(tuple, carried_tuple);
    assert_ne!(tuple, nested);
    assert_eq!(interners.shape_count(), 4);
    assert_eq!(
        interners.shape(tuple),
        &ShapeDescr::Tuple(vec![scalar_layout].into_boxed_slice()),
        "tuple descriptors store child layouts, not child descriptors"
    );
    assert_eq!(
        interners.layout_physical_lanes(TransportLayout::structural(carried_tuple))[0].source,
        PhysicalLaneSource::Carrier,
    );
}

#[test]
fn transport_descriptors_share_across_root_positions() {
    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let add = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let mut store = TransportStore::new(&mut types);
    let interners = store.interners_mut();
    let preinterned = interners.shape_count();

    let lane = interners.intern_lane(LaneDescr {
        ty: int,
        class: TransportClass::Value,
    });
    let shape = interners.intern_shape(ShapeDescr::Lane(lane));
    let add_arrow = types.arrow(&[int, int], int);
    let executable = ExecutableSymbol {
        activation: ActivationSymbol {
            function: add,
            arrow: add_arrow,
            seat: None,
        },
        need: ExecutableNeed::Value,
    };
    let first_position = TransportPosition::ExecutableInput {
        executable: executable.clone(),
        semantic_index: 0,
    };
    let second_position = TransportPosition::Value {
        executable,
        value: ValueId::from_u32(7),
    };
    let callable = interners.intern_callable(CallableDescr {
        function: Some(add),
        arity: 0,
        capture_layouts: vec![TransportLayout::structural(shape)].into_boxed_slice(),
    });
    let same_callable = interners.intern_callable(CallableDescr {
        function: Some(add),
        arity: 0,
        capture_layouts: vec![TransportLayout::structural(shape)].into_boxed_slice(),
    });
    let callable_shape = interners.intern_shape(ShapeDescr::Callable(callable));
    let same_callable_shape = interners.intern_shape(ShapeDescr::Callable(same_callable));

    assert_ne!(first_position, second_position);
    assert_eq!(callable, same_callable);
    assert_eq!(callable_shape, same_callable_shape);
    assert_eq!(interners.callable_count(), 1);
    assert_eq!(interners.shape_count(), preinterned + 2);
    assert_eq!(
        interners.callable(callable),
        &CallableDescr {
            function: Some(add),
            arity: 0,
            capture_layouts: vec![TransportLayout::structural(shape)].into_boxed_slice(),
        },
        "callable descriptors are independent of root-scoped positions"
    );
}

#[test]
fn transport_boundary_descriptors_are_interned_contracts() {
    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let add = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let mut interners = TransportInterners::default();

    let lane = interners.intern_lane(LaneDescr {
        ty: int,
        class: TransportClass::Value,
    });
    let shape = interners.intern_shape(ShapeDescr::Lane(lane));
    let callable = interners.intern_callable(CallableDescr {
        function: Some(add),
        arity: 0,
        capture_layouts: vec![TransportLayout::structural(shape)].into_boxed_slice(),
    });
    let boundary = BoundaryDescr {
        callable,
        surface_arg_layouts: vec![TransportLayout::structural(shape)].into_boxed_slice(),
        published_value_lane: lane,
    };

    let first = interners.intern_boundary(boundary.clone());
    let second = interners.intern_boundary(boundary.clone());

    assert_eq!(first, second);
    assert_eq!(interners.boundary_count(), 1);
    assert_eq!(interners.boundary(first), &boundary);
}

#[test]
fn transport_callable_descriptors_include_ordered_capture_layouts() {
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom();
    let mut functions = FunctionMap::new();
    let add = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let mut interners = TransportInterners::default();

    let int_lane = interners.intern_lane(LaneDescr {
        ty: int,
        class: TransportClass::Value,
    });
    let atom_lane = interners.intern_lane(LaneDescr {
        ty: atom,
        class: TransportClass::Value,
    });
    let shared_callable = interners.intern_callable(CallableDescr {
        function: None,
        arity: 0,
        capture_layouts: Box::default(),
    });
    let shared_shape = interners.intern_shape(ShapeDescr::Callable(shared_callable));
    let int_payload = interners.intern_callable(CallableDescr {
        function: Some(add),
        arity: 0,
        capture_layouts: vec![TransportLayout {
            structural: shared_shape,
            carrier: TransportCarrier::ValueRef(int_lane),
        }]
        .into_boxed_slice(),
    });
    let atom_payload = interners.intern_callable(CallableDescr {
        function: Some(add),
        arity: 0,
        capture_layouts: vec![TransportLayout {
            structural: shared_shape,
            carrier: TransportCarrier::ValueRef(atom_lane),
        }]
        .into_boxed_slice(),
    });

    assert_ne!(
        int_payload, atom_payload,
        "one CallableId cannot key two different ordered capture layouts"
    );
}

#[test]
fn transport_callable_descriptors_share_physical_layout_across_capture_annotations() {
    use super::artifact::{AbiValueRepr, BackendConstructionCapture, BackendValueLayout};
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom();
    let mut functions = FunctionMap::new();
    let apply = functions.reference(ModuleId::GLOBAL, None, "apply", 1);
    let mut interners = TransportInterners::default();
    let any = types.any();
    let lane = interners.intern_lane(LaneDescr {
        ty: any,
        class: TransportClass::Value,
    });
    let shape = interners.intern_shape(ShapeDescr::Lane(lane));
    let capture = |ty| BackendConstructionCapture {
        ty,
        layout: BackendValueLayout {
            structural: shape,
            carrier: TransportCarrier::ValueRef(lane),
            tys: Box::new([any]),
            reprs: Box::new([AbiValueRepr::ValueRef]),
        },
    };
    let annotations = [capture(int), capture(atom)];
    let descriptor = |capture: &BackendConstructionCapture| CallableDescr {
        function: Some(apply),
        arity: 0,
        capture_layouts: Box::new([TransportLayout {
            structural: capture.layout.structural,
            carrier: capture.layout.carrier,
        }]),
    };

    let int_capture = interners.intern_callable(descriptor(&annotations[0]));
    let atom_capture = interners.intern_callable(descriptor(&annotations[1]));

    assert_eq!(
        int_capture, atom_capture,
        "source annotations do not split an identical function, arity, and ordered physical environment"
    );
    assert_eq!(
        annotations.iter().map(|capture| capture.ty).collect::<Vec<_>>(),
        vec![int, atom]
    );
}

/// Tuple fields and callable captures are both sequences of layouts laid end
/// to end, so one reading answers where each one's lanes are. A shape that is
/// one lane, or none, has no fields to answer for.
#[test]
fn field_spans_read_tuple_fields_and_callable_captures_the_same_way() {
    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let add = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let mut interners = TransportInterners::default();

    let int_lane = interners.intern_lane(LaneDescr {
        ty: int,
        class: TransportClass::Value,
    });
    let one_lane = TransportLayout::structural(interners.intern_shape(ShapeDescr::Lane(int_lane)));
    let two_lanes =
        TransportLayout::structural(interners.intern_shape(ShapeDescr::Tuple(Box::new([one_lane, one_lane]))));

    let tuple = interners.intern_shape(ShapeDescr::Tuple(Box::new([one_lane, two_lanes])));
    assert_eq!(
        interners.field_spans(tuple).map(Iterator::collect::<Vec<_>>),
        Some(vec![(one_lane, 0..1), (two_lanes, 1..3)])
    );

    let callable = interners.intern_callable(CallableDescr {
        function: Some(add),
        arity: 1,
        capture_layouts: Box::new([one_lane, two_lanes]),
    });
    let callable = interners.intern_shape(ShapeDescr::Callable(callable));
    assert_eq!(
        interners.field_spans(callable).map(Iterator::collect::<Vec<_>>),
        Some(vec![(one_lane, 0..1), (two_lanes, 1..3)]),
        "a callable's captures occupy the same spans the same layouts would as tuple fields"
    );
    assert_eq!(
        interners.field_layouts(callable),
        Some([one_lane, two_lanes].as_slice()),
        "and the spans are read off that one sequence of fields"
    );

    let nothing = interners.intern_shape(ShapeDescr::Nothing);
    assert!(interners.field_spans(one_lane.structural).is_none());
    assert!(interners.field_spans(nothing).is_none());
    assert_eq!(interners.field_layouts(nothing), None);
}

/// Feeds a hasher only the bytes a value writes, so two values hash alike
/// exactly when they write the same bytes.
#[derive(Default)]
struct WrittenBytes(Vec<u8>);

impl std::hash::Hasher for WrittenBytes {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

fn bytes_written_by(value: &impl std::hash::Hash) -> Vec<u8> {
    let mut hasher = WrittenBytes::default();
    value.hash(&mut hasher);
    hasher.0
}

#[test]
fn an_activation_symbol_is_identified_by_its_function_arrow_and_entry_alone() {
    let mut types = Types::new();
    let int = types.int();
    let arrow = types.arrow(&[int, int], int);
    let entry_arrow = types.arrow(&[int], int);
    let mut functions = FunctionMap::new();
    let add = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let enter = functions.reference(ModuleId::GLOBAL, None, "enter", 1);

    let entered = ActivationSymbol {
        function: add,
        arrow,
        seat: Some(CycleSeat {
            entry: (enter, entry_arrow),
            supplied: SuppliedSlots::default(),
        }),
    };
    let own = ActivationSymbol {
        function: add,
        arrow,
        seat: None,
    };

    assert_eq!(
        bytes_written_by(&entered),
        bytes_written_by(&(add, arrow, Some(((enter, entry_arrow), SuppliedSlots::default())))),
        "hashing an activation symbol writes its function, arrow, entry and supplied slots and nothing derived from them"
    );
    assert_ne!(
        entered, own,
        "the same function at the same arrow is two activations when two different activations entered its cycle"
    );
    assert_eq!(
        own,
        ActivationSymbol {
            function: add,
            arrow,
            seat: None
        }
    );
}

#[test]
fn an_activation_symbol_built_from_a_key_is_exactly_the_keys_function_and_arrow() {
    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let key = ExecutableKey {
        activation: ActivationKey::from_inputs(RootId::for_test(0), function, &[int, int], &mut types),
        need: ExecutableNeed::Value,
    };

    let symbol = ExecutableSymbol::new(&key);

    assert_eq!(
        symbol.activation,
        ActivationSymbol {
            function: key.activation.function,
            arrow: key.activation.arrow,
            seat: None,
        }
    );
    assert_eq!(symbol.need, key.need);
}

#[test]
fn an_activation_symbol_built_from_a_key_keeps_the_entry_of_the_cycle_the_key_runs_in() {
    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let enter = functions.reference(ModuleId::GLOBAL, None, "enter", 1);
    let entry_arrow = types.arrow(&[int], int);
    let activation = ActivationKey::from_inputs(RootId::for_test(0), function, &[int, int], &mut types);
    let seat = CycleSeat {
        entry: (enter, entry_arrow),
        supplied: SuppliedSlots::from_slots([1]),
    };
    let activation = activation.seated(seat, &mut types);
    let key = ExecutableKey {
        activation,
        need: ExecutableNeed::Value,
    };

    let symbol = ExecutableSymbol::new(&key);

    assert_eq!(
        symbol.activation.seat,
        Some(CycleSeat {
            entry: (enter, entry_arrow),
            supplied: SuppliedSlots::from_slots([1]),
        })
    );
}

/// The cursor a matched rest travels in is the one every binary field reads
/// as, so a rest a dispatch holds and a rest a clause body binds share a shape.
#[test]
fn a_store_holds_the_cursor_shape_of_a_binary_field() {
    let mut world = crate::compiler2::World::new();
    let binary = world.types_mut().str_t();
    let held = world.binary_cursor_shape();
    assert_eq!(
        world.intern_cursor_shape(binary),
        held,
        "interning the binary cursor again finds the one the store holds"
    );
    assert!(matches!(world.shape(held), ShapeDescr::Cursor { .. }));
}
