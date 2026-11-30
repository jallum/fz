#[cfg(test)]
mod value_membership_tests {
    use super::super::surface_membership::SurfaceMembershipCensus;
    use super::super::*;
    use crate::compiler2::World;
    use fz_runtime::any_value::{AnyValueRef, StructName};

    /// A fake heap: cons cells and tuples addressed by synthetic words the
    /// reader closures resolve, so no value is ever dereferenced except a
    /// tuple's schema id, which the runtime's own `struct_schema_id` reads off
    /// the pointer.
    /// A struct's first word as the heap lays it out, 16-aligned like a real object.
    #[repr(align(16))]
    struct StructHeader(#[allow(dead_code)] u64);

    struct FakeHeap {
        cells: Vec<(RuntimeAnyValue, RuntimeAnyValue)>,
        tuples: Vec<(Box<StructHeader>, Vec<RuntimeAnyValue>)>,
        module: Module,
    }

    impl FakeHeap {
        fn new(atoms: &[&str]) -> Self {
            let module = Module {
                atoms: crate::fz_ir::ModuleAtoms::from_names(
                    atoms.iter().map(|name| fz_runtime::process::AtomName::from(*name)),
                ),
                ..Module::default()
            };
            Self {
                cells: Vec::new(),
                tuples: Vec::new(),
                module,
            }
        }

        fn atom(&self, name: &str) -> RuntimeAnyValue {
            let id = self
                .module
                .atoms
                .id_of(name)
                .expect("the fake heap must intern every atom a test names");
            RuntimeAnyValue::Atom(id)
        }

        /// Cell `index` lives at the synthetic word `(index + 1) * 8`, which is
        /// never dereferenced and is never null, so it is never the empty list.
        fn cons(&mut self, head: RuntimeAnyValue, tail: RuntimeAnyValue) -> RuntimeAnyValue {
            self.cells.push((head, tail));
            Self::cell_ref(self.cells.len() - 1)
        }

        fn cell_ref(index: usize) -> RuntimeAnyValue {
            let addr = ((index + 1) * 8) as *const u8;
            RuntimeAnyValue::HeapRef(AnyValueRef::from_heap_object(ValueKind::LIST, addr).expect("a list ref"))
        }

        /// A proper list, built right to left.
        fn list(&mut self, elements: &[RuntimeAnyValue]) -> RuntimeAnyValue {
            let mut list = RuntimeAnyValue::EmptyList;
            for element in elements.iter().rev() {
                list = self.cons(*element, list);
            }
            list
        }

        /// A cons cell whose tail is itself: a spine no heap the runtime builds
        /// can hold, and the only way to ask whether the walk's termination is a
        /// fact of the code.
        fn cycle(&mut self, head: RuntimeAnyValue) -> RuntimeAnyValue {
            let cell = self.cons(head, RuntimeAnyValue::EmptyList);
            let index = self.cells.len() - 1;
            self.cells[index].1 = cell;
            cell
        }

        fn tuple(&mut self, schema: u32, fields: Vec<RuntimeAnyValue>) -> RuntimeAnyValue {
            self.struct_of(schema, StructName::Anonymous, fields)
        }

        /// A value of a named struct's schema.
        fn record(&mut self, schema: u32, fields: Vec<RuntimeAnyValue>) -> RuntimeAnyValue {
            self.struct_of(schema, StructName::Named, fields)
        }

        /// Its header is a real struct header word behind a `Box`, because
        /// `struct_schema_id` and `struct_is_named` read it off the value itself.
        fn struct_of(&mut self, schema: u32, name: StructName, fields: Vec<RuntimeAnyValue>) -> RuntimeAnyValue {
            let size = fz_runtime::any_value::SlotLayout::of(fields.len()).size();
            let header = fz_runtime::any_value::struct_header_word(schema, name, fields.len(), size);
            let boxed = Box::new(StructHeader(header));
            let addr = (&*boxed) as *const StructHeader as *const u8;
            self.tuples.push((boxed, fields));
            RuntimeAnyValue::HeapRef(AnyValueRef::from_heap_object(ValueKind::STRUCT, addr).expect("a struct ref"))
        }

        fn cell_of(&self, value: RuntimeAnyValue) -> Option<&(RuntimeAnyValue, RuntimeAnyValue)> {
            let RuntimeAnyValue::HeapRef(value_ref) = value else {
                return None;
            };
            if value_ref.tag() != ValueKind::LIST || value_ref.is_empty_list() {
                return None;
            }
            let index = (value_ref.storage_addr() as usize) / 8;
            self.cells.get(index - 1)
        }

        fn fields_of(&self, value: RuntimeAnyValue) -> Option<&Vec<RuntimeAnyValue>> {
            let addr = value.heap_addr()?;
            self.tuples
                .iter()
                .find(|(header, _)| (&**header) as *const StructHeader as *mut u8 == addr)
                .map(|(_, fields)| fields)
        }
    }

    /// How many escapes the production tripwire reports for one value, asked
    /// the way the interpreter asks it: answer the test, and observe what it
    /// admitted. `arities` registers the schema id of each tuple arity the test
    /// names, which is the runtime's own numbering the interpreter hands in.
    fn escapes(
        heap: &FakeHeap,
        predicate: &RuntimeTypePredicate,
        value: RuntimeAnyValue,
        arities: &[(usize, u32)],
    ) -> usize {
        let tuple_schema_ids = arities.iter().copied().collect::<HashMap<_, _>>();
        let named_schema_ids = HashMap::default();
        let callables = |_: u64| None;
        let fields =
            |value: RuntimeAnyValue, index: usize| heap.fields_of(value).and_then(|fields| fields.get(index)).copied();
        let list_head = |value: RuntimeAnyValue| heap.cell_of(value).map(|(head, _)| *head);
        let list_tail = |value: RuntimeAnyValue| heap.cell_of(value).map(|(_, tail)| *tail);
        let reader = RuntimeValueReader {
            module: &heap.module,
            tuple_schema_ids: &tuple_schema_ids,
            named_schema_ids: &named_schema_ids,
            captures: &|_, _| None,
            callables: &callables,
            fields: &fields,
            list_head: &list_head,
            list_tail: &list_tail,
            map_module: &|_| NamedSchema::None,
        };
        let census = SurfaceMembershipCensus::install();
        if matches_runtime_type_predicate(predicate, &reader, value) {
            surface_membership::observe(predicate, &reader, value);
        }
        census.escapes()
    }

    fn list_test(shapes: FiniteSet<ListShape>, heads: Vec<RuntimeTypePredicate>) -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.lists = ListShapes::exact(shapes, heads);
        predicate
    }

    fn any_shape() -> FiniteSet<ListShape> {
        FiniteSet::finite([ListShape::Empty, ListShape::NonEmpty])
    }

    fn ints() -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.ints = FiniteSet::any();
        predicate
    }

    fn atom_test(name: &str) -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.atoms = FiniteSet::lit(name.to_string());
        predicate
    }

    /// The two readings agree on a list the clause actually names: every
    /// element answers the one element question, so there is nothing to report.
    #[test]
    fn a_list_whose_every_element_answers_the_head_question_is_inside_the_surface() {
        let mut heap = FakeHeap::new(&["ok"]);
        let value = heap.list(&[RuntimeAnyValue::Int(1), RuntimeAnyValue::Int(2)]);
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![ints()]), value, &[]), 0);
    }

    /// THE ACCEPTANCE RESIDUE, which is the whole point of the instrument: the
    /// head admits, the TAIL does not, and only the `Full` reading can say so.
    #[test]
    fn a_list_whose_tail_leaves_the_head_question_is_outside_the_surface() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let value = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![ints()]), value, &[]), 1);
    }

    /// PER-CLAUSE HOMOGENEITY, not a union of heads. `[int] | [:ok]` names two
    /// list types and `[1, :ok]` is neither, so reading the clauses' heads as
    /// one set would admit it and lose the correlation the clauses keep.
    #[test]
    fn a_mixed_list_belongs_to_no_clause_of_a_union_of_homogeneous_list_clauses() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let value = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        let two_clauses = list_test(any_shape(), vec![ints(), atom_test("ok")]);
        assert_eq!(escapes(&heap, &two_clauses, value, &[]), 1);
    }

    /// The same list under ONE clause whose ELEMENT type is that union is
    /// inside, because a clause is one homogeneous element type and this one
    /// names both. The false escape the per-clause reading must not produce.
    #[test]
    fn a_mixed_list_belongs_to_one_clause_whose_element_type_is_that_union() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let value = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        let mut element = ints();
        element.atoms = FiniteSet::lit("ok".to_string());
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![element]), value, &[]), 0);
    }

    /// The walk composes: an element that is itself a list is asked under
    /// `Full` too, so `[[1], [:ok]]` leaves `[[int]]` one level in.
    #[test]
    fn an_element_that_is_itself_a_list_is_asked_the_same_way() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let inner_ints = heap.list(&[RuntimeAnyValue::Int(1)]);
        let inner_atoms = heap.list(&[ok]);
        let value = heap.list(&[inner_ints, inner_atoms]);
        let list_of_int_lists = list_test(any_shape(), vec![list_test(any_shape(), vec![ints()])]);
        assert_eq!(escapes(&heap, &list_of_int_lists, value, &[]), 1);
    }

    /// `[]` carries nothing for a body to misread, which is the `[]` exception
    /// stated on the value side: no reading can refuse it.
    #[test]
    fn the_empty_list_carries_no_element_to_refuse() {
        let heap = FakeHeap::new(&["ok"]);
        assert_eq!(
            escapes(
                &heap,
                &list_test(any_shape(), vec![ints()]),
                RuntimeAnyValue::EmptyList,
                &[]
            ),
            0
        );
    }

    /// An axis that asks no head has no `Full` content, so it reports nothing:
    /// honest inertness for exactly the clauses fz-kdt.146's degrade rule could
    /// not shape, rather than a guess about elements nobody projected.
    #[test]
    fn a_list_axis_that_asks_no_head_reports_nothing_rather_than_guessing() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let value = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        let mut shape_only = RuntimeTypePredicate::none();
        shape_only.lists = ListShapes::shape_only(any_shape());
        assert_eq!(escapes(&heap, &shape_only, value, &[]), 0);
    }

    /// A list held in a TUPLE position is walked through that position, because
    /// the scope is threaded through `matches_tuple_shape` already.
    #[test]
    fn a_list_held_in_a_tuple_position_is_walked_through_that_position() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let payload = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        let tag = heap.atom("ok");
        let value = heap.tuple(7, vec![tag, payload]);
        let mut predicate = RuntimeTypePredicate::none();
        predicate.tuples = TupleShapes::exact(vec![vec![atom_test("ok"), list_test(any_shape(), vec![ints()])]]);
        assert_eq!(escapes(&heap, &predicate, value, &[(2, 7)]), 1);
    }

    /// An element question that admits everything refuses nothing, however
    /// heterogeneous the spine: the surface named all of it.
    #[test]
    fn an_element_question_that_admits_everything_refuses_nothing() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let value = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        let element = RuntimeTypePredicate::any();
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![element]), value, &[]), 0);
    }

    /// A COFINITE head set is "every atom but these", and the walk reads it the
    /// way the head load does -- admitting what it does not exclude, refusing
    /// what it does.
    #[test]
    fn a_cofinite_element_question_refuses_exactly_what_it_excludes() {
        let mut heap = FakeHeap::new(&["ok", "err", "other"]);
        let other = heap.atom("other");
        let err = heap.atom("err");
        let mut element = RuntimeTypePredicate::none();
        element.atoms = FiniteSet {
            values: ["ok".to_string()].into_iter().collect(),
            cofinite: true,
        };
        let admitted = heap.list(&[other, err]);
        assert_eq!(
            escapes(&heap, &list_test(any_shape(), vec![element.clone()]), admitted, &[]),
            0,
        );
        let ok = heap.atom("ok");
        let excluded = heap.list(&[other, ok]);
        assert_eq!(
            escapes(&heap, &list_test(any_shape(), vec![element]), excluded, &[]),
            1,
            "the excluded atom is an element outside the clause, wherever in the spine it sits",
        );
    }

    /// A content-blind element axis (maps, binaries) is decided by kind alone,
    /// so it reads the same under both scopes and a list of them never reports.
    #[test]
    fn a_content_blind_element_axis_reads_the_same_under_both_scopes() {
        let mut heap = FakeHeap::new(&["ok"]);
        let map = RuntimeAnyValue::HeapRef(
            AnyValueRef::from_heap_object(ValueKind::MAP, 0x1000 as *const u8).expect("a map ref"),
        );
        let value = heap.list(&[map, map]);
        let mut element = RuntimeTypePredicate::none();
        element.maps = true;
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![element]), value, &[]), 0);
    }

    /// Intent: a test for `pid` or `ref` is exact on the value's kind. A word
    /// that is an integer, a float, an atom or the other opaque kind fails it,
    /// and the type that is `any` still admits both.
    #[test]
    fn a_pid_test_and_a_reference_test_each_admit_only_their_own_kind() {
        let mut world = World::new();
        let pid = world.types_mut().pid();
        let reference = world.types_mut().reference();
        let any = world.types_mut().any();
        let int = world.types_mut().int();
        let pid_or_reference = world.types_mut().union(pid, reference);
        let heap = FakeHeap::new(&["ok"]);
        let tuple_schema_ids = HashMap::default();
        let named_schema_ids = HashMap::default();
        let callables = |_: u64| None;
        let fields = |_: RuntimeAnyValue, _: usize| None;
        let list_head = |_: RuntimeAnyValue| None;
        let list_tail = |_: RuntimeAnyValue| None;
        let reader = RuntimeValueReader {
            module: &heap.module,
            tuple_schema_ids: &tuple_schema_ids,
            named_schema_ids: &named_schema_ids,
            captures: &|_, _| None,
            callables: &callables,
            fields: &fields,
            list_head: &list_head,
            list_tail: &list_tail,
            map_module: &|_| NamedSchema::None,
        };
        let a_pid = RuntimeAnyValue::Opaque(ValueKind::PID, 5);
        let a_reference = RuntimeAnyValue::Opaque(ValueKind::REF, 5);
        let others = [RuntimeAnyValue::Int(5), RuntimeAnyValue::Float(5), heap.atom("ok")];
        let admits =
            |ty, value| matches_runtime_type_predicate(&world.types().runtime_type_predicate(&ty), &reader, value);

        assert!(admits(pid, a_pid));
        assert!(!admits(pid, a_reference), "a reference is not a pid");
        assert!(admits(reference, a_reference));
        assert!(!admits(reference, a_pid), "a pid is not a reference");
        assert!(admits(pid_or_reference, a_pid) && admits(pid_or_reference, a_reference));
        assert!(admits(any, a_pid) && admits(any, a_reference));
        for other in others {
            assert!(!admits(pid, other), "{other:?} is not a pid");
            assert!(!admits(reference, other), "{other:?} is not a reference");
        }
        assert!(
            !admits(int, a_pid) && !admits(int, a_reference),
            "a pid word is not an integer"
        );
    }

    #[test]
    fn real_struct_predicates_distinguish_foo_alone_from_plain_map_unions_and_complements() {
        let mut world = World::new();
        let foo_name = ModuleName::from_segments(vec!["Pkg".into(), "Foo".into()]);
        let foo = world.reference_module(foo_name.clone());
        let int = world.types_mut().int();
        let foo_value = world.struct_value_ty(foo, &["value".to_string()], &[int]);
        let foo_envelope = world.types_mut().runtime_type_test_envelope(foo_value);
        let any = world.types_mut().any();
        let not_foo = world.types_mut().difference(any, foo_envelope);
        let raw_not_foo = world.types_mut().difference(any, foo_value);
        let map_top = world.types_mut().map_top();
        let foo_or_map = world.types_mut().union(foo_value, map_top);
        let foo_predicate = world.types().runtime_type_predicate(&foo_value);
        let not_foo_predicate = world.types().runtime_type_predicate(&not_foo);
        let raw_not_foo_predicate = world.types().runtime_type_predicate(&raw_not_foo);
        let foo_or_map_predicate = world.types().runtime_type_predicate(&foo_or_map);

        let mut heap = FakeHeap::new(&[]);
        heap.module
            .struct_schemas
            .insert(foo_name.clone(), vec!["value".to_string()]);
        let map = RuntimeAnyValue::HeapRef(
            AnyValueRef::from_heap_object(ValueKind::MAP, 0x1000 as *const u8).expect("a map ref"),
        );
        let struct_value = heap.record(7, vec![RuntimeAnyValue::Int(1)]);
        let tuple_schema_ids = HashMap::default();
        let named_schema_ids = HashMap::from_iter([(foo_name, 7)]);
        let callables = |_: u64| None;
        let fields =
            |value: RuntimeAnyValue, index: usize| heap.fields_of(value).and_then(|fields| fields.get(index)).copied();
        let list_head = |_: RuntimeAnyValue| None;
        let list_tail = |_: RuntimeAnyValue| None;
        let reader = RuntimeValueReader {
            module: &heap.module,
            tuple_schema_ids: &tuple_schema_ids,
            named_schema_ids: &named_schema_ids,
            captures: &|_, _| None,
            callables: &callables,
            fields: &fields,
            list_head: &list_head,
            list_tail: &list_tail,
            map_module: &|_| NamedSchema::None,
        };
        assert!(matches_runtime_type_predicate(&foo_predicate, &reader, struct_value));
        assert!(!matches_runtime_type_predicate(&foo_predicate, &reader, map));
        assert!(
            !matches_runtime_type_predicate(&not_foo_predicate, &reader, struct_value),
            "the real complement of Foo must reject a registered Foo value"
        );
        assert!(matches_runtime_type_predicate(&not_foo_predicate, &reader, map));
        assert!(
            matches_runtime_type_predicate(&raw_not_foo_predicate, &reader, struct_value),
            "a raw shaped subtraction must preserve the Foo residue whose fields runtime tests cannot inspect"
        );
        assert!(matches_runtime_type_predicate(
            &not_foo_predicate,
            &reader,
            RuntimeAnyValue::Int(1)
        ));
        assert!(matches_runtime_type_predicate(
            &foo_or_map_predicate,
            &reader,
            struct_value
        ));
        assert!(matches_runtime_type_predicate(&foo_or_map_predicate, &reader, map));
    }

    /// A map in the entries layout is the struct whose module it names: a
    /// struct's test admits it, the plain-map test refuses it, and the test
    /// for every map admits it either way.
    #[test]
    fn a_map_in_the_entries_layout_is_tested_by_the_module_it_names() {
        let mut world = World::new();
        let foo_name = ModuleName::from_segments(vec!["Pkg".into(), "Foo".into()]);
        let foo = world.reference_module(foo_name.clone());
        let int = world.types_mut().int();
        let foo_value = world.struct_value_ty(foo, &["value".to_string()], &[int]);
        let foo_envelope = world.types_mut().runtime_type_test_envelope(foo_value);
        let map_top = world.types_mut().map_top();
        let not_foo_map = world.types_mut().difference(map_top, foo_envelope);
        let plain_map = world.types_mut().plain_map();
        let is_foo = world.types().runtime_type_predicate(&foo_value);
        let is_plain = world.types().runtime_type_predicate(&plain_map);
        let is_map = world.types().runtime_type_predicate(&map_top);
        let is_other_map = world.types().runtime_type_predicate(&not_foo_map);

        let mut heap = FakeHeap::new(&[]);
        heap.module
            .struct_schemas
            .insert(foo_name.clone(), vec!["value".to_string()]);
        let map_at = |addr: usize| {
            RuntimeAnyValue::HeapRef(
                AnyValueRef::from_heap_object(ValueKind::MAP, addr as *const u8).expect("a map ref"),
            )
        };
        let (naming_none, naming_foo, naming_undeclared) = (map_at(0x1000), map_at(0x2000), map_at(0x3000));
        let map_module = |value: RuntimeAnyValue| match value {
            value if value == naming_foo => NamedSchema::Schema(7),
            value if value == naming_undeclared => NamedSchema::Undeclared,
            _ => NamedSchema::None,
        };
        let tuple_schema_ids = HashMap::default();
        let named_schema_ids = HashMap::from_iter([(foo_name, 7)]);
        let callables = |_: u64| None;
        let fields = |_: RuntimeAnyValue, _: usize| None;
        let list_head = |_: RuntimeAnyValue| None;
        let list_tail = |_: RuntimeAnyValue| None;
        let reader = RuntimeValueReader {
            module: &heap.module,
            tuple_schema_ids: &tuple_schema_ids,
            named_schema_ids: &named_schema_ids,
            captures: &|_, _| None,
            callables: &callables,
            fields: &fields,
            list_head: &list_head,
            list_tail: &list_tail,
            map_module: &map_module,
        };
        let admits =
            |predicate: &RuntimeTypePredicate, value| matches_runtime_type_predicate(predicate, &reader, value);

        assert!(admits(&is_foo, naming_foo));
        assert!(!admits(&is_foo, naming_none));
        assert!(!admits(&is_foo, naming_undeclared));

        assert!(admits(&is_plain, naming_none));
        assert!(!admits(&is_plain, naming_foo));
        assert!(!admits(&is_plain, naming_undeclared));

        for value in [naming_none, naming_foo, naming_undeclared] {
            assert!(admits(&is_map, value));
        }

        assert!(admits(&is_other_map, naming_none));
        assert!(admits(&is_other_map, naming_undeclared));
        assert!(!admits(&is_other_map, naming_foo));
    }

    /// An IMPROPER list's tail is not an element: the walk stops there rather
    /// than judging a value the list type never described.
    #[test]
    fn an_improper_tail_is_not_an_element_and_ends_the_walk() {
        let mut heap = FakeHeap::new(&["ok"]);
        let improper = heap.cons(RuntimeAnyValue::Int(1), RuntimeAnyValue::Int(2));
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![ints()]), improper, &[]), 0);
        let ok = heap.atom("ok");
        let atom_tailed = heap.cons(RuntimeAnyValue::Int(1), ok);
        assert_eq!(
            escapes(&heap, &list_test(any_shape(), vec![ints()]), atom_tailed, &[]),
            0,
            "an atom tail is not an element either",
        );
    }

    /// What the representation declines to show, the instrument does not judge:
    /// a cons cell the reader cannot open ends the walk silently, exactly as an
    /// unreadable head ends the `Lowered` reading.
    #[test]
    fn a_head_the_representation_declines_to_show_is_not_judged() {
        let heap = FakeHeap::new(&["ok"]);
        let orphan = RuntimeAnyValue::HeapRef(
            AnyValueRef::from_heap_object(ValueKind::LIST, 0x9000 as *const u8).expect("a list ref"),
        );
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![ints()]), orphan, &[]), 0);
    }

    /// A CALLABLE element is decided by the construction word the backend
    /// minted it with, which no scope changes: a closure the question names is
    /// never a false escape, and one it does not name is refused by BOTH
    /// readings, so it is never an escape either.
    #[test]
    fn a_callable_element_is_decided_by_its_construction_under_both_scopes() {
        let mut heap = FakeHeap::new(&["ok"]);
        // A real closure object: word 0 is the header, word 1 the code word.
        let object: Box<[u64; 2]> = Box::new([0, 66]);
        let addr = (&*object) as *const [u64; 2] as *const u8;
        let closure =
            RuntimeAnyValue::HeapRef(AnyValueRef::from_heap_object(ValueKind::CLOSURE, addr).expect("a closure ref"));
        let value = heap.list(&[closure, closure]);

        let shape = CallableShape {
            target: ClosureTarget(66),
            captures: vec![list_test(any_shape(), vec![ints()])],
        };
        let mut element = RuntimeTypePredicate::none();
        element.callables = CallableShapes::exact(vec![shape.clone()]);
        let tuple_schema_ids = HashMap::default();
        let named_schema_ids = HashMap::default();
        let callables = move |code: u64| (code == 66).then(|| shape.clone());
        let fields =
            |value: RuntimeAnyValue, index: usize| heap.fields_of(value).and_then(|fields| fields.get(index)).copied();
        let list_head = |value: RuntimeAnyValue| heap.cell_of(value).map(|(head, _)| *head);
        let list_tail = |value: RuntimeAnyValue| heap.cell_of(value).map(|(_, tail)| *tail);
        let reader = RuntimeValueReader {
            module: &heap.module,
            tuple_schema_ids: &tuple_schema_ids,
            named_schema_ids: &named_schema_ids,
            captures: &|_, _| None,
            callables: &callables,
            fields: &fields,
            list_head: &list_head,
            list_tail: &list_tail,
            map_module: &|_| NamedSchema::None,
        };
        let predicate = list_test(any_shape(), vec![element]);
        let census = SurfaceMembershipCensus::install();
        assert!(
            matches_runtime_type_predicate(&predicate, &reader, value),
            "the construction these closures carry is the one the element question names",
        );
        surface_membership::observe(&predicate, &reader, value);
        assert_eq!(
            census.escapes(),
            0,
            "a capture question is answered off the construction word, not off the value's contents, \
             so it reads the same under both scopes",
        );
    }

    /// Termination is a fact of the walk, not of the heap it reads: a spine
    /// that never ends is abandoned at [`ELEMENT_WALK_LIMIT`] and reported as
    /// inside, because a report that can hang the program it instruments is
    /// worse than a report that stops.
    #[test]
    fn a_spine_that_never_ends_is_abandoned_at_the_walk_limit() {
        let mut heap = FakeHeap::new(&["ok"]);
        let value = heap.cycle(RuntimeAnyValue::Int(1));
        assert_eq!(escapes(&heap, &list_test(any_shape(), vec![ints()]), value, &[]), 0);
        let ok = heap.atom("ok");
        let atoms_forever = heap.cycle(ok);
        assert_eq!(
            escapes(&heap, &list_test(any_shape(), vec![ints()]), atoms_forever, &[]),
            0,
            "and a cycle the question refuses at its first element is refused, not walked",
        );
    }

    /// A `[]`-only clause beside a cons clause puts no head question of its
    /// own, so the cons clause's is the only element question and the empty
    /// list is still inside.
    #[test]
    fn an_empty_list_clause_beside_a_cons_clause_asks_only_the_cons_clauses_question() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let test = list_test(any_shape(), vec![ints()]);
        assert_eq!(escapes(&heap, &test, RuntimeAnyValue::EmptyList, &[]), 0);
        let ints_only = heap.list(&[RuntimeAnyValue::Int(1), RuntimeAnyValue::Int(2)]);
        assert_eq!(escapes(&heap, &test, ints_only, &[]), 0);
        let mixed = heap.list(&[RuntimeAnyValue::Int(1), ok]);
        assert_eq!(escapes(&heap, &test, mixed, &[]), 1);
    }

    /// Three levels: a tuple holding a list of tuples whose own position is a
    /// list. The refusal is four loads deep and the walk must still find it.
    #[test]
    fn a_tuple_inside_a_list_inside_a_tuple_is_walked_to_the_bottom() {
        let mut heap = FakeHeap::new(&["ok", "err"]);
        let ok = heap.atom("ok");
        let err = heap.atom("err");
        let good_inner = heap.list(&[RuntimeAnyValue::Int(2)]);
        let bad_inner = heap.list(&[err]);
        let good = heap.tuple(7, vec![RuntimeAnyValue::Int(1), good_inner]);
        let bad = heap.tuple(7, vec![RuntimeAnyValue::Int(1), bad_inner]);
        let spine = heap.list(&[good, bad]);
        let outer = heap.tuple(7, vec![ok, spine]);

        let mut inner_tuple = RuntimeTypePredicate::none();
        inner_tuple.tuples = TupleShapes::exact(vec![vec![ints(), list_test(any_shape(), vec![ints()])]]);
        let mut predicate = RuntimeTypePredicate::none();
        predicate.tuples = TupleShapes::exact(vec![vec![atom_test("ok"), list_test(any_shape(), vec![inner_tuple])]]);
        assert_eq!(escapes(&heap, &predicate, outer, &[(2, 7)]), 1);
    }

    /// A clause that would admit a LATER element does not rescue an earlier
    /// one: per-clause homogeneity is order-blind.
    #[test]
    fn a_clause_that_admits_a_later_element_does_not_rescue_an_earlier_one() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let two_clauses = list_test(any_shape(), vec![ints(), atom_test("ok")]);
        let atom_first = heap.list(&[ok, RuntimeAnyValue::Int(1)]);
        assert_eq!(escapes(&heap, &two_clauses, atom_first, &[]), 1);
        let all_atoms = heap.list(&[ok, ok]);
        assert_eq!(escapes(&heap, &two_clauses, all_atoms, &[]), 0);
    }

    /// A callable element minted from a construction the clause does not name
    /// is outside it, wherever in the spine it sits.
    #[test]
    fn a_callable_element_from_a_construction_the_clause_never_named_is_outside_it() {
        let mut heap = FakeHeap::new(&["ok"]);
        let named: Box<[u64; 2]> = Box::new([0, 66]);
        let other: Box<[u64; 2]> = Box::new([0, 67]);
        let closure = |object: &[u64; 2]| {
            RuntimeAnyValue::HeapRef(
                AnyValueRef::from_heap_object(ValueKind::CLOSURE, object as *const [u64; 2] as *const u8)
                    .expect("a closure ref"),
            )
        };
        let value = heap.list(&[closure(&named), closure(&other)]);

        let shape = CallableShape {
            target: ClosureTarget(66),
            captures: Vec::new(),
        };
        let mut element = RuntimeTypePredicate::none();
        element.callables = CallableShapes::exact(vec![shape.clone()]);
        let predicate = list_test(any_shape(), vec![element]);

        let tuple_schema_ids = HashMap::default();
        let named_schema_ids = HashMap::default();
        let callables = move |code: u64| {
            (code == 66).then(|| shape.clone()).or_else(|| {
                (code == 67).then(|| CallableShape {
                    target: ClosureTarget(67),
                    captures: Vec::new(),
                })
            })
        };
        let fields =
            |value: RuntimeAnyValue, index: usize| heap.fields_of(value).and_then(|fields| fields.get(index)).copied();
        let list_head = |value: RuntimeAnyValue| heap.cell_of(value).map(|(head, _)| *head);
        let list_tail = |value: RuntimeAnyValue| heap.cell_of(value).map(|(_, tail)| *tail);
        let reader = RuntimeValueReader {
            module: &heap.module,
            tuple_schema_ids: &tuple_schema_ids,
            named_schema_ids: &named_schema_ids,
            captures: &|_, _| None,
            callables: &callables,
            fields: &fields,
            list_head: &list_head,
            list_tail: &list_tail,
            map_module: &|_| NamedSchema::None,
        };
        let census = SurfaceMembershipCensus::install();
        assert!(matches_runtime_type_predicate(&predicate, &reader, value));
        surface_membership::observe(&predicate, &reader, value);
        assert_eq!(census.escapes(), 1);
    }

    /// An improper tail DEEP in the spine still ends the walk, and a refusal
    /// before it is still found.
    #[test]
    fn an_improper_tail_deeper_in_the_spine_ends_the_walk_where_it_sits() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let test = list_test(any_shape(), vec![ints()]);
        let improper = heap.cons(RuntimeAnyValue::Int(1), RuntimeAnyValue::Int(2));
        let deep = heap.cons(RuntimeAnyValue::Int(0), improper);
        assert_eq!(escapes(&heap, &test, deep, &[]), 0);
        let refused_then_improper = {
            let tail = heap.cons(ok, RuntimeAnyValue::Int(2));
            heap.cons(RuntimeAnyValue::Int(0), tail)
        };
        assert_eq!(escapes(&heap, &test, refused_then_improper, &[]), 1);
    }

    /// A nested clause that admits only NON-EMPTY lists refuses an empty
    /// element, which no head load can see.
    #[test]
    fn an_empty_inner_list_leaves_an_element_clause_that_admits_only_cons_cells() {
        let mut heap = FakeHeap::new(&["ok"]);
        let inner = heap.list(&[RuntimeAnyValue::Int(1)]);
        let value = heap.list(&[inner, RuntimeAnyValue::EmptyList]);
        let non_empty_ints = list_test(FiniteSet::lit(ListShape::NonEmpty), vec![ints()]);
        assert_eq!(
            escapes(&heap, &list_test(any_shape(), vec![non_empty_ints]), value, &[]),
            1
        );
    }

    /// THE WALK LIMIT IS A FALSE NEGATIVE, and this pins where it starts: a
    /// refusal at the last index the walk reaches is reported, and the same
    /// refusal one element further out is not.
    #[test]
    fn the_walk_limit_is_where_a_refusal_stops_being_reported() {
        let mut heap = FakeHeap::new(&["ok"]);
        let ok = heap.atom("ok");
        let test = list_test(any_shape(), vec![ints()]);

        let mut elements = vec![RuntimeAnyValue::Int(1); ELEMENT_WALK_LIMIT - 1];
        elements.push(ok);
        let at_the_last_judged_index = heap.list(&elements);
        assert_eq!(escapes(&heap, &test, at_the_last_judged_index, &[]), 1);

        let mut elements = vec![RuntimeAnyValue::Int(1); ELEMENT_WALK_LIMIT];
        elements.push(ok);
        let one_past_it = heap.list(&elements);
        assert_eq!(
            escapes(&heap, &test, one_past_it, &[]),
            0,
            "past the limit the walk reports nothing, which is a MISSED escape, not a clean list",
        );
    }
}
