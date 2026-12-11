//! Which arities the other-structs axis takes, asked of the predicate alone.
//!
//! The axis is the one place a door used to derive its own answer instead of
//! reading the predicate's, and no source program can reach the difference: the
//! projection only ever turns the axis on together with a tuple axis that
//! already admits every arity. So the discriminating case is built by hand
//! here, at the layer every door reads.
//!
//! The rest of what a predicate answers is asked in the module's own `tests`,
//! whose helpers these reuse.

use self::tests::{atom, ints, tuple_of};
use super::*;

/// One exact arity-3 shape whose middle position is a 2-tuple. Arity 2 is a
/// question this test asks INSIDE a value and never of a whole one, so it is
/// not among the arities the tuple axis names.
fn nested_pair_in_a_triple() -> RuntimeTypePredicate {
    let mut predicate = tuple_of(vec![vec![atom("ok"), tuple_of(vec![vec![ints(), ints()]]), ints()]]);
    predicate.allow_other_structs = true;
    predicate
}

/// Naming is a TOP-LEVEL reading, so a whole 2-tuple belongs to the
/// other-structs axis even though the test asks about 2-tuples at depth.
///
/// This is the distinction a door loses by reading its own registered tuple
/// schemas: a schema is registered per arity at every depth
/// (`tuple_arities_at_every_depth`), so the nested 2 would exclude a top-level
/// 2-tuple that the axis admits.
#[test]
fn the_other_structs_axis_admits_an_arity_only_a_nested_position_names() {
    let admitted = nested_pair_in_a_triple().other_struct_arities();
    assert!(
        admitted.contains(&2),
        "arity 2 is named only by a nested position, so the tuple axis does not speak for a whole 2-tuple"
    );
    assert!(
        !admitted.contains(&3),
        "arity 3 is the tuple axis' own, and the two axes cover each unnamed struct exactly once"
    );
}

/// The whole-value reading agrees with the axis: a nested arity is one the
/// other-structs axis admits, so no shape of the tuple axis may refuse it.
#[test]
fn a_whole_tuple_of_a_nested_arity_is_never_refused_on_its_shape() {
    let predicate = nested_pair_in_a_triple();
    assert!(matches!(predicate.tuple_positions(2), TuplePositions::Always));
    assert!(matches!(predicate.tuple_positions(3), TuplePositions::AnyOf(_)));
}

/// A value held unboxed in a scalar lane reaches one axis, so a test that
/// admits all of that axis or none of it has the same answer for every value
/// in the lane, and a test that names some atoms has to look at the value.
#[test]
fn a_scalar_lane_is_settled_when_its_axis_admits_all_or_none() {
    let mut predicate = RuntimeTypePredicate::none();
    predicate.ints = FiniteSet::any();
    assert_eq!(predicate.settled_for_scalar_lane(ValueKind::INT), Some(true));
    assert_eq!(predicate.settled_for_scalar_lane(ValueKind::FLOAT), Some(false));
    assert_eq!(predicate.settled_for_scalar_lane(ValueKind::ATOM), Some(false));

    predicate.atoms = FiniteSet::lit("ok".to_string());
    assert_eq!(
        predicate.settled_for_scalar_lane(ValueKind::ATOM),
        None,
        "naming some atoms is a membership check on the value"
    );
    assert_eq!(
        predicate.settled_for_scalar_lane(ValueKind::MAP),
        None,
        "no scalar lane holds a map"
    );
}

/// A test admits a list when its list axis names any shape, and not otherwise,
/// so a variable typed as an integer is never asked a list question.
#[test]
fn a_predicate_admits_a_list_only_when_its_list_axis_names_a_shape() {
    let mut predicate = RuntimeTypePredicate::none();
    predicate.ints = FiniteSet::any();
    assert!(!predicate.admits_a_list());

    predicate.lists = ListShapes::shape_only(FiniteSet::finite([ListShape::NonEmpty]));
    assert!(predicate.admits_a_list());
    assert!(RuntimeTypePredicate::any().admits_a_list());
}

fn atom_names_of(predicate: &RuntimeTypePredicate) -> Vec<String> {
    let mut names = Vec::new();
    predicate.each_atom_name(&mut |name| names.push(name.to_string()));
    names.sort();
    names
}

/// A test that compares an atom's id has to have the atom in the table, at
/// whatever depth the comparison happens: the predicate's own atoms, a list's
/// head, a tuple's position (under a list too), and a closure's capture.
#[test]
fn each_atom_name_reaches_every_atom_the_test_compares() {
    let mut cofinite = RuntimeTypePredicate::none();
    cofinite.atoms = FiniteSet::cofinite(["excluded".to_string()]);
    let mut capture = RuntimeTypePredicate::none();
    capture.callables = CallableShapes::exact(vec![CallableShape {
        target: ClosureTarget(1),
        captures: vec![atom("captured")],
    }]);
    let mut under_a_list = RuntimeTypePredicate::none();
    under_a_list.lists = ListShapes::exact(
        FiniteSet::finite([ListShape::NonEmpty]),
        vec![ConsQuestion::head_only(tuple_of(vec![vec![
            ints(),
            atom("under_a_list"),
        ]]))],
    );
    let mut predicate = tuple_of(vec![vec![atom("shallow"), cofinite, capture, under_a_list]]);
    predicate.atoms = FiniteSet::lit("own".to_string());

    assert_eq!(
        atom_names_of(&predicate),
        ["captured", "excluded", "own", "shallow", "under_a_list"],
    );
}

#[cfg(test)]
mod bitstring_alignment_tests {
    use super::super::*;

    #[test]
    fn a_whole_byte_test_admits_binaries_and_no_partial_bitstring() {
        let test = BitstringAlignment::WHOLE_BYTES;
        assert!(test.admits(0) && test.admits(8) && test.admits(64));
        assert!(!test.admits(3) && !test.admits(12));
        assert!(test.asks_length());
    }

    #[test]
    fn a_partial_byte_test_admits_the_bitstrings_that_are_not_binaries() {
        let test = BitstringAlignment::PARTIAL_BYTE;
        assert!(test.admits(3) && test.admits(12));
        assert!(!test.admits(0) && !test.admits(8));
        assert!(test.asks_length());
    }

    #[test]
    fn a_test_that_admits_both_reads_only_the_tag() {
        let test = BitstringAlignment::ANY;
        assert!(test.admits(0) && test.admits(3));
        assert!(!test.asks_length());
        assert!(!BitstringAlignment::NONE.asks_length());
    }

    #[test]
    fn containment_and_overlap_follow_the_two_lengths() {
        let (whole, partial, any) = (
            BitstringAlignment::WHOLE_BYTES,
            BitstringAlignment::PARTIAL_BYTE,
            BitstringAlignment::ANY,
        );
        assert!(any.contains_all(whole) && any.contains_all(partial));
        assert!(!whole.contains_all(any) && !whole.contains_all(partial));
        assert!(whole.overlaps(any) && !whole.overlaps(partial));
        assert!(!BitstringAlignment::NONE.overlaps(any));
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;

    /// Widen this test to admit everything on `axis` and nothing more.
    ///
    /// This is the table read the other way: a field no axis names would be
    /// left at `none()` by the fold below, and `any()` would not come out.
    fn widen_to_top_on(predicate: &mut RuntimeTypePredicate, axis: RuntimeTestAxis) {
        match axis {
            RuntimeTestAxis::Ints => predicate.ints = FiniteSet::any(),
            RuntimeTestAxis::Floats => predicate.floats = FiniteSet::any(),
            RuntimeTestAxis::Atoms => predicate.atoms = FiniteSet::any(),
            RuntimeTestAxis::Lists => predicate.lists = ListShapes::any(),
            RuntimeTestAxis::Tuples => predicate.tuples = TupleShapes::any(),
            RuntimeTestAxis::NamedStructs => predicate.named_structs = FiniteSet::any(),
            RuntimeTestAxis::OtherStructs => predicate.allow_other_structs = true,
            RuntimeTestAxis::Maps => predicate.maps = true,
            RuntimeTestAxis::Binaries => predicate.bitstrings = BitstringAlignment::ANY,
            RuntimeTestAxis::Callables => predicate.callables = CallableShapes::any(),
            RuntimeTestAxis::Resources => predicate.resources = true,
            RuntimeTestAxis::Opaques => predicate.opaques = FiniteSet::any(),
        }
    }

    /// A test that admits exactly the floats, for use as a capture question.
    fn floats() -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.floats = FiniteSet::any();
        predicate
    }

    fn construction(target: u32, captures: Vec<RuntimeTypePredicate>) -> CallableShape {
        CallableShape {
            target: ClosureTarget(target),
            captures,
        }
    }

    pub(super) fn tuple_of(shapes: Vec<Vec<RuntimeTypePredicate>>) -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.tuples = TupleShapes::exact(shapes);
        predicate
    }

    /// The decomposition a lowering reads off a tuple whose fields it holds.
    ///
    /// A lowering that already has the positions in hand cannot ask a schema id
    /// anything, so it asks the predicate instead: refuse outright, admit
    /// outright, or match one of these shapes.
    #[test]
    fn tuple_positions_answers_for_a_value_that_is_a_tuple_of_that_arity() {
        let tagged = tuple_of(vec![
            vec![atom("cont"), ints()],
            vec![atom("halt"), ints()],
            vec![ints()],
        ]);
        assert!(matches!(tagged.tuple_positions(3), TuplePositions::Never));
        let TuplePositions::AnyOf(pairs) = tagged.tuple_positions(2) else {
            panic!("an exact axis names the shapes of an arity it admits");
        };
        assert_eq!(pairs.len(), 2, "only the shapes of that arity are candidates");
        assert!(pairs.iter().all(|shape| shape.len() == 2));
        let TuplePositions::AnyOf(singles) = tagged.tuple_positions(1) else {
            panic!("the one-field shape is its own candidate set");
        };
        assert_eq!(singles.len(), 1);

        let mut arity_only = RuntimeTypePredicate::none();
        arity_only.tuples = TupleShapes::arity_only(FiniteSet::lit(2));
        assert!(
            matches!(arity_only.tuple_positions(2), TuplePositions::Always),
            "an inexact axis says nothing about the payloads, so every 2-tuple passes"
        );
        assert!(matches!(arity_only.tuple_positions(3), TuplePositions::Never));

        let mut cofinite = RuntimeTypePredicate::none();
        cofinite.tuples = TupleShapes::arity_only(FiniteSet::cofinite([2]));
        assert!(
            matches!(cofinite.tuple_positions(2), TuplePositions::Never),
            "a cofinite arity set names the arities it refuses"
        );
        assert!(matches!(cofinite.tuple_positions(3), TuplePositions::Always));

        assert!(matches!(
            RuntimeTypePredicate::none().tuple_positions(2),
            TuplePositions::Never
        ));
        assert!(matches!(
            RuntimeTypePredicate::any().tuple_positions(2),
            TuplePositions::Always
        ));
    }

    /// The other-structs axis admits whatever the tuple axis does not name.
    ///
    /// So a test carrying it cannot refuse a tuple on its shape: the value is
    /// admitted by that axis instead, and a lowering deciding per position has
    /// to say so rather than answer from the shapes alone.
    #[test]
    fn tuple_positions_admits_every_arity_the_other_structs_axis_covers() {
        let mut pairs = tuple_of(vec![vec![atom("cont"), ints()]]);
        pairs.allow_other_structs = true;
        assert!(
            matches!(pairs.tuple_positions(2), TuplePositions::AnyOf(_)),
            "an arity the tuple axis names is still decided by its shapes"
        );
        assert!(
            matches!(pairs.tuple_positions(3), TuplePositions::Always),
            "an arity it does not name is admitted by the other-structs axis"
        );
    }

    /// A CONSTRUCTION'S ANNOTATION SETTLES ADMISSION ONLY BY CONTAINMENT.
    ///
    /// A construction's capture types are the annotation its mint stamped, and
    /// the LAYOUT the capture was stored in is the construction's, not the
    /// value's. So a wrapper closed over `int | float` is listed by a test of
    /// `int` captures only for the closures whose held value answers `int`,
    /// and never outright; a test naming a capture question the annotation is
    /// INSIDE lists it with no read at all.
    #[test]
    fn a_union_capture_construction_is_listed_outright_only_by_a_test_that_contains_it() {
        let mut int_or_float = ints();
        int_or_float.floats = FiniteSet::any();
        let minted = construction(66, vec![int_or_float.clone()]);

        let narrow = CallableShapes::exact(vec![construction(66, vec![ints()])]);
        assert!(
            narrow.targets().values.contains(&ClosureTarget(66)),
            "the two do name one function, so nothing but the captures can separate them",
        );
        assert_eq!(
            narrow.listing(&minted),
            Listing::ByCaptures(vec![vec![(0, ints())]]),
            "the code word names the construction and the held value answers `int`",
        );
        assert!(
            narrow.admits(&minted, |_, _| true),
            "a closure holding an int is admitted"
        );
        assert!(
            !narrow.admits(&minted, |_, _| false),
            "a closure holding a float is not handed to a body whose capture lane is an int",
        );

        let never_asks = |_: usize, _: &RuntimeTypePredicate| -> bool { panic!("the annotation settles it") };
        let equal = CallableShapes::exact(vec![construction(66, vec![int_or_float.clone()])]);
        assert_eq!(
            equal.listing(&minted),
            Listing::Listed,
            "the construction's own shape lists it"
        );
        assert!(equal.admits(&minted, never_asks));

        let mut wider = int_or_float;
        wider.atoms = FiniteSet::any();
        let wide = CallableShapes::exact(vec![construction(66, vec![wider])]);
        assert_eq!(
            wide.listing(&minted),
            Listing::Listed,
            "and so does any shape that contains it"
        );
        assert!(wide.admits(&minted, never_asks));

        let other_function = CallableShapes::exact(vec![construction(68, vec![ints()])]);
        assert_eq!(
            other_function.listing(&minted),
            Listing::Unlisted,
            "a different function is a different word"
        );
        assert!(!other_function.admits(&minted, never_asks));
    }

    /// A test whose shapes the construction overlaps asks each held value its
    /// own question, and only the positions the annotation leaves open.
    #[test]
    fn a_capture_the_annotation_settles_is_not_asked_of_the_held_value() {
        let mut int_or_float = ints();
        int_or_float.floats = FiniteSet::any();
        let minted = construction(66, vec![ints(), int_or_float]);
        let test = CallableShapes::exact(vec![construction(66, vec![ints(), ints()])]);

        let mut asked = Vec::new();
        assert!(test.admits(&minted, |index, _| {
            asked.push(index);
            true
        }));
        assert_eq!(
            asked,
            vec![1],
            "position 0 lies inside `int`, so only position 1 is read"
        );
    }

    /// A function type states how many arguments its functions take, and a
    /// test of it admits a closure of that arity only. Two tests of different
    /// arities are a real separation: the closure's header answers both.
    #[test]
    fn a_test_of_an_arity_admits_only_callables_of_that_arity() {
        let unary = CallableShapes::of_arities(FiniteSet::lit(1));
        let binary = CallableShapes::of_arities(FiniteSet::lit(2));
        let either = CallableShapes::of_arities(FiniteSet::finite([1, 2]));
        let every = CallableShapes::any();

        assert!(!unary.is_any() && !unary.is_none(), "it admits some callables, not all");
        assert!(unary.arities().contains(&1) && !unary.arities().contains(&2));
        assert!(CallableShapes::of_arities(FiniteSet::none()).is_none());

        assert!(!unary.overlaps(&binary), "no closure takes one argument and two");
        assert!(!unary.erasing_overlap(&binary), "and the header tells them apart");
        assert!(either.contains_all(&unary) && either.contains_all(&binary));
        assert!(!unary.contains_all(&either));
        assert!(every.contains_all(&unary) && !unary.contains_all(&every));

        let named = CallableShapes::exact(vec![CallableShape {
            target: ClosureTarget(66),
            captures: vec![],
        }]);
        assert!(
            unary.overlaps(&named) && !unary.contains_all(&named),
            "a named construction does not say its arity here, so the two may meet and neither is known to hold the other",
        );
    }

    /// The callable axis is PER POSITION: it separates exactly as far as its
    /// capture questions do, and erases exactly where they erase.
    ///
    /// Two constructions of one function over disjoint capture types are a
    /// real separation -- a seat may put either first. Two over capture types
    /// that meet only through what a capture's own test cannot see past are
    /// not, and the seat owes them the surface-coverage check (fz-kdt.131).
    #[test]
    fn the_callable_axis_erases_exactly_where_its_captures_do() {
        let over_int = CallableShapes::exact(vec![construction(66, vec![ints()])]);
        let over_float = CallableShapes::exact(vec![construction(66, vec![floats()])]);
        let mut both = RuntimeTypePredicate::none();
        both.callables = over_int;
        let mut other = RuntimeTypePredicate::none();
        other.callables = over_float;
        assert!(
            !both.overlaps(&other),
            "int and float captures are disjoint, so no construction passes both tests",
        );
        assert!(
            !both.overlaps_on_an_erasing_axis(&other),
            "and a disjoint capture position is a separation the seat may rely on",
        );

        let int_list = cons_of(vec![ints()]);
        let int_or_atom_list = cons_of(vec![{
            let mut heads = ints();
            heads.atoms = FiniteSet::any();
            heads
        }]);
        let mut over_int_list = RuntimeTypePredicate::none();
        over_int_list.callables = CallableShapes::exact(vec![construction(66, vec![int_list])]);
        let mut over_wider_list = RuntimeTypePredicate::none();
        over_wider_list.callables = CallableShapes::exact(vec![construction(66, vec![int_or_atom_list])]);
        assert!(
            over_int_list.overlaps(&over_wider_list),
            "`[int]` and `[int | :ok]` admit the same cons cells at the head",
        );
        assert!(
            over_int_list.overlaps_on_an_erasing_axis(&over_wider_list),
            "and they disagree only about a tail no test reads, so the callable axis must \
             report the erasure through the capture rather than claim a separation",
        );

        let coarse = RuntimeTypePredicate {
            callables: CallableShapes::any(),
            ..RuntimeTypePredicate::none()
        };
        assert!(
            coarse.overlaps_on_an_erasing_axis(&both),
            "and an unconstrained callable axis claims no capture separation",
        );
    }

    /// The invariant behind fz-kdt.119 item 6: the axis table is the whole
    /// lattice, so nothing a predicate carries can escape the classification
    /// `overlaps_on_an_erasing_axis` and the three lowerings are written
    /// against.
    #[test]
    fn the_axis_table_names_every_axis_a_predicate_carries() {
        let mut built = RuntimeTypePredicate::none();
        for axis in RuntimeTestAxis::ALL {
            widen_to_top_on(&mut built, axis);
        }
        assert_eq!(
            built,
            RuntimeTypePredicate::any(),
            "an axis the table does not name would leave its field at none() here; \
             add it to RuntimeTestAxis::ALL and to every lowering's match",
        );
    }

    /// Every axis is reachable by some runtime value: a test the runtime can
    /// never be asked is not a test, and a value that reaches no axis is one
    /// no arm can claim.
    #[test]
    fn every_axis_is_reached_by_some_runtime_value_kind() {
        let mut reached = BTreeSet::new();
        for kind in [
            ValueKind::LIST,
            ValueKind::MAP,
            ValueKind::BITSTRING,
            ValueKind::CLOSURE,
            ValueKind::RESOURCE,
            ValueKind::STRUCT,
        ] {
            // A heap value's axes are a function of its tag alone, which is
            // what `of_value` reads; the address is never dereferenced here.
            let axes = axes_for_tag(kind);
            reached.extend(axes.iter().copied());
        }
        reached.extend(RuntimeTestAxis::of_value(RuntimeAnyValue::Int(0)).iter().copied());
        reached.extend(RuntimeTestAxis::of_value(RuntimeAnyValue::Float(0)).iter().copied());
        reached.extend(RuntimeTestAxis::of_value(RuntimeAnyValue::Atom(0)).iter().copied());
        reached.extend(
            RuntimeTestAxis::of_value(RuntimeAnyValue::Opaque(ValueKind::PID, 0))
                .iter()
                .copied(),
        );
        reached.extend(
            RuntimeTestAxis::of_value(RuntimeAnyValue::Opaque(ValueKind::REF, 0))
                .iter()
                .copied(),
        );
        reached.extend(RuntimeTestAxis::of_value(RuntimeAnyValue::EmptyList).iter().copied());
        assert_eq!(
            reached,
            RuntimeTestAxis::ALL.into_iter().collect::<BTreeSet<_>>(),
            "an axis no value kind reaches is a question the runtime is never asked",
        );
    }

    fn axes_for_tag(kind: ValueKind) -> &'static [RuntimeTestAxis] {
        match kind {
            ValueKind::LIST => &[RuntimeTestAxis::Lists],
            ValueKind::MAP => &[RuntimeTestAxis::Maps, RuntimeTestAxis::NamedStructs],
            ValueKind::BITSTRING => &[RuntimeTestAxis::Binaries],
            ValueKind::CLOSURE => &[RuntimeTestAxis::Callables],
            ValueKind::RESOURCE => &[RuntimeTestAxis::Resources],
            ValueKind::STRUCT => &[
                RuntimeTestAxis::Tuples,
                RuntimeTestAxis::NamedStructs,
                RuntimeTestAxis::OtherStructs,
            ],
            _ => &[],
        }
    }

    /// The classification and the relation it feeds must agree: an axis is
    /// erasing exactly when two tests saturating it overlap erasingly.
    #[test]
    fn the_precision_table_is_what_overlaps_on_an_erasing_axis_reports() {
        for axis in RuntimeTestAxis::ALL {
            let mut saturated = RuntimeTypePredicate::none();
            widen_to_top_on(&mut saturated, axis);
            let erases = saturated.overlaps_on_an_erasing_axis(&saturated);
            match axis.precision() {
                AxisPrecision::Separating => assert!(!erases, "{axis:?} is classified separating but reports erasing"),
                // A saturated per-position axis is its own coarse reading --
                // every arity, every element -- so it erases. The per-position
                // shapes and the head questions are what make it separate, and
                // those are the neighbouring tests' business.
                AxisPrecision::Erasing | AxisPrecision::PerPosition => {
                    assert!(erases, "{axis:?} is classified erasing but reports separating")
                }
            }
        }
    }

    /// A binary test reads the bit length's byte alignment and nothing a
    /// brand could change (utf8 shares the representation), so passing it is
    /// being a whole-byte string: the axis separates the way `Ints` does.
    #[test]
    fn the_binaries_axis_separates_because_a_binary_has_one_representation() {
        assert_eq!(RuntimeTestAxis::Binaries.precision(), AxisPrecision::Separating);
        assert_eq!(RuntimeTestAxis::Ints.precision(), AxisPrecision::Separating);
    }

    fn tuple(shapes: Vec<Vec<RuntimeTypePredicate>>) -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.tuples = TupleShapes::exact(shapes);
        predicate
    }

    pub(super) fn atom(name: &str) -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.atoms = FiniteSet::lit(name.to_string());
        predicate
    }

    pub(super) fn ints() -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.ints = FiniteSet::any();
        predicate
    }

    fn list_of_anything() -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.lists = ListShapes::any();
        predicate
    }

    /// A cons-only test whose head asks `heads`.
    fn cons_of(heads: Vec<RuntimeTypePredicate>) -> RuntimeTypePredicate {
        let mut predicate = RuntimeTypePredicate::none();
        predicate.lists = ListShapes::exact(
            FiniteSet::lit(ListShape::NonEmpty),
            heads.into_iter().map(ConsQuestion::head_only).collect(),
        );
        predicate
    }

    /// THE ONE-SIDED-FILTER LAW, stated as a property (fz-kdt.107 step 3).
    ///
    /// A head load rejects exactly and accepts erasingly, so DISJOINT heads
    /// are the only claimable separation and any overlap at all erases. The
    /// second half is the one that was refuted by measurement: reading
    /// "the heads differ" as separation seats `[int]` ahead of `[int | :ok]`,
    /// and `[1, :ok]` then reaches a body that reads every element as an int.
    #[test]
    fn list_heads_separate_only_where_they_are_disjoint() {
        let ints_list = cons_of(vec![ints()]);
        let atoms_list = cons_of(vec![atom("ok")]);
        let mixed_list = cons_of(vec![{
            let mut mixed = ints();
            mixed.atoms = FiniteSet::lit("ok".to_string());
            mixed
        }]);

        assert!(
            !ints_list.overlaps(&atoms_list),
            "disjoint heads are disjoint tests: no list has a first element that is both",
        );
        assert!(
            !ints_list.overlaps_on_an_erasing_axis(&atoms_list),
            "disjoint heads are the one separation a head load can claim",
        );

        assert!(
            ints_list.overlaps(&mixed_list),
            "[1, ..] passes both a [int] head test and a [int | :ok] one",
        );
        assert!(
            ints_list.overlaps_on_an_erasing_axis(&mixed_list),
            "heads that overlap at all erase: the head says nothing about the tail, so a seat \
             must fall back to surface coverage",
        );
        assert!(
            ints_list.contained_in(&mixed_list) && !mixed_list.contained_in(&ints_list),
            "and the narrower head is still the narrower test",
        );
    }

    /// THE `[]` EXCEPTION: two tests meeting only at the empty list do not
    /// erase, because `[]` is one value carrying nothing for a body to
    /// misread -- the same reason the atom axis separates.
    #[test]
    fn two_tests_meeting_only_at_the_empty_list_do_not_erase() {
        let mut empty_or_ints = RuntimeTypePredicate::none();
        empty_or_ints.lists = ListShapes::exact(
            FiniteSet::finite([ListShape::Empty, ListShape::NonEmpty]),
            vec![ConsQuestion::head_only(ints())],
        );
        let mut empty_or_atoms = RuntimeTypePredicate::none();
        empty_or_atoms.lists = ListShapes::exact(
            FiniteSet::finite([ListShape::Empty, ListShape::NonEmpty]),
            vec![ConsQuestion::head_only(atom("ok"))],
        );
        assert!(
            empty_or_ints.overlaps(&empty_or_atoms),
            "both admit [], so one value passes both tests",
        );
        assert!(
            !empty_or_ints.overlaps_on_an_erasing_axis(&empty_or_atoms),
            "meeting at [] is not a blind meeting: the value carries nothing either body reads",
        );
    }

    /// A head the projection could not name is a head the seat may not read as
    /// separation: the shape-only reading erases against everything that
    /// admits a cons cell.
    #[test]
    fn a_head_blind_list_axis_erases_against_every_cons_test() {
        let blind = list_of_anything();
        let ints_list = cons_of(vec![ints()]);
        assert!(
            blind.overlaps_on_an_erasing_axis(&ints_list),
            "what the projection declines to ask, a seat may not claim as separation",
        );
        assert!(
            ints_list.contained_in(&blind) && !blind.contained_in(&ints_list),
            "the shape-only reading is the over-approximation, so it contains the exact one",
        );
    }

    /// fz-kdt.145, the constructive invariant: every arity ANY sub-predicate
    /// can reach is reported, so every lowering registers a schema for it.
    ///
    /// The prototype of the list axis reported tuple arities through tuple
    /// positions only. An arity reachable solely through a list HEAD went
    /// unregistered, the interpreter's head test rejected the tuple it could
    /// not name, and the JIT -- which registers from the same walk but reads
    /// schema ids the native driver had already minted -- said yes: three
    /// interpreter-only parity breaks from one missing recursion. The walk is
    /// now one exhaustive match over the axis table
    /// (`RuntimeTypePredicate::sub_predicates_on`), so the next nested axis
    /// cannot repeat it without failing to compile.
    #[test]
    fn every_arity_a_sub_predicate_can_reach_is_reported_for_registration() {
        let triple = tuple(vec![vec![ints(), ints(), ints()]]);
        let through_a_head = cons_of(vec![triple]);
        assert_eq!(
            through_a_head.tuple_arities_at_every_depth(),
            BTreeSet::from([3]),
            "an arity reachable only through a list head is still an arity the test asks about",
        );

        let pair_over_a_list = tuple(vec![vec![atom("ok"), through_a_head]]);
        assert_eq!(
            pair_over_a_list.tuple_arities_at_every_depth(),
            BTreeSet::from([2, 3]),
            "and the walk composes: a head inside a position inside a tuple reports every rung",
        );
    }

    /// The P1 claim in lattice terms: two annotated tagged tuples are two
    /// questions, and the seat may treat the difference as separation.
    #[test]
    fn tagged_tuples_that_differ_at_an_atom_position_are_two_questions() {
        let cont = tuple(vec![vec![atom("cont"), ints()]]);
        let halt = tuple(vec![vec![atom("halt"), ints()]]);
        assert_ne!(cont, halt, "the two tests must not be one question");
        assert!(!cont.overlaps(&halt), "no value passes both tests");
        assert!(
            !cont.overlaps_on_an_erasing_axis(&halt),
            "an atom position separates, so a seat needs no surface check here",
        );
    }

    /// fz-kdt.138 in lattice terms: a LIST position is decided like any other,
    /// so it separates exactly as far as the list axis itself does -- by shape,
    /// and by disjoint heads -- and no further.
    ///
    /// This is `dispatch_nested_list_position_separates`' claim one layer down.
    /// Every pair here used to be ONE question, because the position was
    /// excluded from the lattice and from all three lowerings alike.
    #[test]
    fn a_nested_list_position_is_a_question_like_any_other() {
        let mut empty_list = RuntimeTypePredicate::none();
        empty_list.lists = ListShapes::exact(FiniteSet::lit(ListShape::Empty), Vec::new());
        let initial = tuple(vec![vec![empty_list, ints()]]);
        let grown = tuple(vec![vec![cons_of(vec![ints()]), ints()]]);
        assert!(
            !initial.overlaps(&grown),
            "the shapes disagree about the position's SHAPE, so no tuple passes both tests",
        );
        assert!(
            !initial.overlaps_on_an_erasing_axis(&grown),
            "a position the lowerings decide is separation a seat may claim",
        );

        let of_atoms = tuple(vec![vec![cons_of(vec![atom("ok")]), ints()]]);
        assert!(
            !grown.overlaps(&of_atoms),
            "and disjoint HEADS separate the position too, one nesting level in",
        );

        let mut int_or_atom = ints();
        int_or_atom.atoms = FiniteSet::lit("ok".to_string());
        let of_either = tuple(vec![vec![cons_of(vec![int_or_atom]), ints()]]);
        assert!(
            grown.overlaps(&of_either) && grown.overlaps_on_an_erasing_axis(&of_either),
            "the one-sided-filter law holds inside a position: heads that OVERLAP still \
             erase, because the tail behind them is what neither test reads",
        );
    }

    /// Correlation survives the projection: a two-clause union is two shapes,
    /// and the cross terms neither clause names are not admitted.
    #[test]
    fn two_tuple_clauses_stay_two_shapes() {
        let mixed = tuple(vec![vec![atom("cont"), ints()], vec![atom("halt"), atom("ok")]]);
        let list_payload = tuple(vec![vec![atom("cont"), list_of_anything()]]);
        assert!(
            !mixed.overlaps(&list_payload),
            "a list position is a question, so {{:cont, [..]}} and {{:cont, int}} are two of them",
        );
        let cross_of_exact_positions = tuple(vec![vec![atom("cont"), atom("ok")]]);
        assert!(
            !mixed.overlaps(&cross_of_exact_positions),
            "{{:cont, :ok}} is a cross term neither clause names, and the shapes keep it out: \
             joining the clauses position-wise would have admitted it",
        );
    }

    /// Containment is per position, and a wider position is what widens a
    /// shape.
    #[test]
    fn a_shape_contains_another_when_every_position_does() {
        let mut cont_or_halt = RuntimeTypePredicate::none();
        cont_or_halt.atoms = FiniteSet::finite(["cont".to_string(), "halt".to_string()]);
        let wide = tuple(vec![vec![cont_or_halt, ints()]]);
        let narrow = tuple(vec![vec![atom("cont"), ints()]]);
        assert!(
            narrow.contained_in(&wide),
            "a narrower atom position is a narrower shape"
        );
        assert!(!wide.contained_in(&narrow), "and containment is not mutual");
        assert!(
            wide.overlaps(&narrow),
            "a {{:cont, 3}} passes both, so the pair is a seating question at all",
        );
        assert!(
            !wide.overlaps_on_an_erasing_axis(&narrow),
            "and every position they overlap at separates, so precision may settle the seat \
             without a surface-coverage check",
        );
    }

    /// An inexact clause degrades to the arity-only reading rather than
    /// claiming a precision the projection could not produce.
    #[test]
    fn an_inexact_tuple_axis_is_the_arity_only_reading() {
        let exact = tuple(vec![vec![atom("cont"), ints()]]);
        let arity_only = RuntimeTypePredicate::tuple_arity(2);
        assert!(exact.contained_in(&arity_only), "every shape is inside its own arity");
        assert!(
            !arity_only.contained_in(&exact),
            "and the arity admits more than the shape"
        );
        assert!(exact.overlaps(&arity_only));
        assert!(
            exact.overlaps_on_an_erasing_axis(&arity_only),
            "an arity-only test sees nothing of the payload, so it separates nothing",
        );
    }

    /// The arity reading is derived from the shapes, so the coarse callers and
    /// the precise ones can never disagree about which tuples are admitted.
    #[test]
    fn the_arity_reading_is_derived_from_the_shapes() {
        let predicate = tuple(vec![vec![atom("cont"), ints()], vec![ints(), ints(), ints()]]);
        assert_eq!(*predicate.tuples.arities(), FiniteSet::finite([2, 3]));
        assert_eq!(*RuntimeTypePredicate::none().tuples.arities(), FiniteSet::none());
        assert_eq!(*RuntimeTypePredicate::any().tuples.arities(), FiniteSet::any());
        assert_eq!(
            *RuntimeTypePredicate::tuple_arity(3).tuples.arities(),
            FiniteSet::lit(3)
        );
    }

    /// Nested arities are reported, because a nested position can only be
    /// tested where the runtime has a schema to name.
    #[test]
    fn every_nested_tuple_arity_is_reported_for_schema_registration() {
        let inner = tuple(vec![vec![ints(), ints(), ints()]]);
        let outer = tuple(vec![vec![atom("ok"), inner]]);
        assert_eq!(
            outer.tuple_arities_at_every_depth(),
            BTreeSet::from([2, 3]),
            "the inner 3-tuple's schema is what makes the nested position askable",
        );
    }
}
