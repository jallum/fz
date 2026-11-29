//! A union of tagged tuples and bare atoms held in the lanes of its
//! [`ShapeDescr::Union`] shape: field 0 is the tag, and field `i` is the `i`th
//! field of the member the tag names, or a filler where that member is
//! shorter.
//!
//! Every reader here tests the tag before it reads a field past it, so a
//! filler is never read as a value. A value enters the lanes from a member it
//! is known to be, from one boxed reference whose member is asked at run time,
//! or from the lanes of another union shape; it leaves them as the one tuple
//! (or atom) the tag names, built where it escapes.

use super::*;
use crate::compiler2::LaneVariant;
use crate::compiler2::transport::PhysicalLaneSource;

impl<T: crate::telemetry::Telemetry> NativeLowerer<'_, '_, T> {
    /// A value as the lanes of the union `shape`.
    pub(super) fn encode_union_lanes(
        &mut self,
        ctx: &mut NativeFnCtx,
        executable: &BackendExecutable,
        value_id: Option<ValueId>,
        value: &NativeBoundValue,
        shape: ShapeId,
        lanes: &mut Vec<Var>,
    ) -> Result<(), FatalError> {
        match value {
            NativeBoundValue::Transport {
                shape: held,
                lanes: held_lanes,
            } if *held == shape => {
                lanes.extend(held_lanes.iter().copied());
                Ok(())
            }
            NativeBoundValue::Transport {
                shape: held,
                lanes: held_lanes,
            } if self.world.union_variants(*held).is_some() => {
                self.encode_held_union_lanes(ctx, executable, *held, held_lanes, shape, lanes)
            }
            NativeBoundValue::Runtime(var) if self.is_boxed_union(ctx, executable, value_id, *var) => {
                self.encode_boxed_union_lanes(ctx, executable, *var, shape, lanes)
            }
            _ => {
                let fields = self.member_fields(ctx, executable, value_id, value)?;
                let layouts = self.union_lane_layouts(shape);
                self.push_member_lanes(ctx, executable, &fields, &layouts, lanes)
            }
        }
    }

    /// A union held as lanes, built whole: the tuple of the member the tag
    /// names, made of its first `arity` fields, or the tag itself for a bare
    /// atom.
    pub(super) fn materialize_union_lanes(
        &mut self,
        ctx: &mut NativeFnCtx,
        shape: ShapeId,
        lanes: &[Var],
    ) -> Result<Var, FatalError> {
        let variants = self.world.union_variants(shape).ok_or(FatalError)?;
        let fields = self.transport_field_views(shape, lanes)?;
        let tag = union_tag_lane(&fields)?;
        let whole = ctx.builder.fresh_var();
        let done_b = ctx.builder.block(vec![whole]);
        self.per_variant(
            ctx,
            &variants,
            |this, ctx, variant, member_b, next_b| {
                this.branch_on_tag(ctx, tag, variant, member_b, next_b);
                Ok(())
            },
            |this, ctx, variant| {
                let built = this.build_member(ctx, &fields, variant)?;
                ctx.set_term(Term::Goto(done_b, vec![built]));
                Ok(())
            },
        )?;
        ctx.current_block = done_b;
        Ok(whole)
    }

    /// The type test of a union held as lanes: it admits the value when some
    /// member the test admits is the one held. A member's own test is the
    /// test's reading of a tuple of that arity, one position at a time.
    pub(super) fn union_lane_type_test(
        &mut self,
        ctx: &mut NativeFnCtx,
        shape: ShapeId,
        lanes: &[Var],
        predicate: &RuntimeTypePredicate,
    ) -> Result<DispatchAnswer, FatalError> {
        let variants = self.world.union_variants(shape).ok_or(FatalError)?;
        let fields = self.transport_field_views(shape, lanes)?;
        let tag = union_tag_lane(&fields)?;
        let mut admitted = DispatchAnswer::Static(false);
        for variant in variants.iter() {
            let is_member = DispatchAnswer::Runtime(self.tag_is(ctx, tag, &variant.tag));
            let matched = if variant.arity == 0 {
                let admits_atom = predicate.atoms.values.contains(&variant.tag) != predicate.atoms.cofinite;
                is_member.and(ctx, DispatchAnswer::Static(admits_atom))
            } else {
                match predicate.tuple_positions(variant.arity) {
                    TuplePositions::Never => DispatchAnswer::Static(false),
                    TuplePositions::Always => is_member,
                    TuplePositions::AnyOf(shapes) => {
                        let mut some_shape = DispatchAnswer::Static(false);
                        for positions in shapes {
                            let mut every = DispatchAnswer::Static(true);
                            for (position, field) in positions.iter().zip(&fields) {
                                let answer = self.lane_form_type_test(ctx, field, position)?;
                                every = every.and(ctx, answer);
                            }
                            some_shape = some_shape.or(ctx, every);
                        }
                        is_member.and(ctx, some_shape)
                    }
                }
            };
            admitted = admitted.or(ctx, matched);
        }
        Ok(admitted)
    }

    /// Whether a union held as lanes equals the atom `value`: it does when the
    /// member that atom names is a bare atom and the tag lane holds it.
    pub(super) fn union_lane_equals_atom(
        &mut self,
        ctx: &mut NativeFnCtx,
        shape: ShapeId,
        lanes: &[Var],
        value: &GroundValue,
    ) -> Result<DispatchAnswer, FatalError> {
        let variants = self.world.union_variants(shape).ok_or(FatalError)?;
        let Some(atom) = dispatch_atom_name(value) else {
            return Ok(DispatchAnswer::Static(false));
        };
        if !variants.iter().any(|variant| variant.arity == 0 && variant.tag == atom) {
            return Ok(DispatchAnswer::Static(false));
        }
        let fields = self.transport_field_views(shape, lanes)?;
        let tag = union_tag_lane(&fields)?;
        Ok(DispatchAnswer::Runtime(self.tag_is(ctx, tag, atom)))
    }

    /// Whether a union held as lanes is a tuple of `arity`: whether its tag
    /// names a member of that arity.
    pub(super) fn union_lane_is_tuple_of(
        &mut self,
        ctx: &mut NativeFnCtx,
        shape: ShapeId,
        lanes: &[Var],
        arity: usize,
    ) -> Result<DispatchAnswer, FatalError> {
        let variants = self.world.union_variants(shape).ok_or(FatalError)?;
        let fields = self.transport_field_views(shape, lanes)?;
        let tag = union_tag_lane(&fields)?;
        let mut admitted = DispatchAnswer::Static(false);
        for variant in variants.iter().filter(|variant| variant.arity == arity) {
            let is_member = DispatchAnswer::Runtime(self.tag_is(ctx, tag, &variant.tag));
            admitted = admitted.or(ctx, is_member);
        }
        Ok(admitted)
    }

    /// The lanes of a union that exists as one reference: each member is
    /// asked for in turn, and its block reads its own fields off the value
    /// and hands the lanes to one join.
    fn encode_boxed_union_lanes(
        &mut self,
        ctx: &mut NativeFnCtx,
        executable: &BackendExecutable,
        var: Var,
        shape: ShapeId,
        lanes: &mut Vec<Var>,
    ) -> Result<(), FatalError> {
        let variants = self.world.union_variants(shape).ok_or(FatalError)?;
        let layouts = self.union_lane_layouts(shape);
        let (done_b, joined) = self.union_join(ctx, &layouts);
        self.per_variant(
            ctx,
            &variants,
            |this, ctx, variant, member_b, next_b| this.branch_when_boxed_is(ctx, var, variant, member_b, next_b),
            |this, ctx, variant| {
                let fields = boxed_member_fields(ctx, var, variant);
                this.hand_member_lanes(ctx, executable, &fields, &layouts, done_b)
            },
        )?;
        ctx.current_block = done_b;
        lanes.extend(joined);
        Ok(())
    }

    /// A union held in the lanes of another union shape, laid out in `shape`'s
    /// lanes with no allocation: the tag names the member held, and that
    /// member's fields move to where `shape` keeps them.
    fn encode_held_union_lanes(
        &mut self,
        ctx: &mut NativeFnCtx,
        executable: &BackendExecutable,
        held: ShapeId,
        held_lanes: &[Var],
        shape: ShapeId,
        lanes: &mut Vec<Var>,
    ) -> Result<(), FatalError> {
        let variants = self.world.union_variants(held).ok_or(FatalError)?;
        let fields = self.transport_field_views(held, held_lanes)?;
        let tag = union_tag_lane(&fields)?;
        let layouts = self.union_lane_layouts(shape);
        let (done_b, joined) = self.union_join(ctx, &layouts);
        self.per_variant(
            ctx,
            &variants,
            |this, ctx, variant, member_b, next_b| {
                this.branch_on_tag(ctx, tag, variant, member_b, next_b);
                Ok(())
            },
            |this, ctx, variant| {
                let member = &fields[..variant.arity.max(1)];
                this.hand_member_lanes(ctx, executable, member, &layouts, done_b)
            },
        )?;
        ctx.current_block = done_b;
        lanes.extend(joined);
        Ok(())
    }

    /// One block per member, tried in order: `branch` leaves the current
    /// block for the member's block when the value is that member and for the
    /// next try otherwise, and `arm` fills the member's block. The last member
    /// is the value by elimination, so it is not asked for.
    fn per_variant(
        &mut self,
        ctx: &mut NativeFnCtx,
        variants: &[LaneVariant],
        mut branch: impl FnMut(&mut Self, &mut NativeFnCtx, &LaneVariant, BlockId, BlockId) -> Result<(), FatalError>,
        mut arm: impl FnMut(&mut Self, &mut NativeFnCtx, &LaneVariant) -> Result<(), FatalError>,
    ) -> Result<(), FatalError> {
        let (last, asked) = variants.split_last().ok_or(FatalError)?;
        for variant in asked {
            let member_b = ctx.builder.block(vec![]);
            let next_b = ctx.builder.block(vec![]);
            branch(self, ctx, variant, member_b, next_b)?;
            ctx.current_block = member_b;
            arm(self, ctx, variant)?;
            ctx.current_block = next_b;
        }
        arm(self, ctx, last)
    }

    /// The block every member's lanes join at, and its parameters: one per
    /// physical lane of `layouts`, typed as the lane is.
    fn union_join(&mut self, ctx: &mut NativeFnCtx, layouts: &[TransportLayout]) -> (BlockId, Vec<Var>) {
        let lane_tys = layouts
            .iter()
            .flat_map(|layout| self.world.layout_lane_ids(*layout))
            .map(|lane| self.world.lane(lane).ty)
            .collect::<Vec<_>>();
        let params = ctx.typed_params(lane_tys.iter());
        (ctx.builder.block(params.clone()), params)
    }

    /// The layout of each field of the union `shape`, the tag first. Read by
    /// index because encoding needs `&mut self` between fields.
    fn union_lane_layouts(&self, shape: ShapeId) -> Vec<TransportLayout> {
        let width = self.world.shape(shape).lane_fields().map_or(0, <[_]>::len);
        (0..width).map(|index| self.field_layout(shape, index)).collect()
    }

    /// Branches to `member_b` when the tag lane names `variant`.
    fn branch_on_tag(
        &mut self,
        ctx: &mut NativeFnCtx,
        tag: Var,
        variant: &LaneVariant,
        member_b: BlockId,
        next_b: BlockId,
    ) {
        let is = self.tag_is(ctx, tag, &variant.tag);
        ctx.set_term(Term::If {
            cond: is,
            then_b: member_b,
            else_b: next_b,
            origin: BranchOrigin::ClauseDispatch,
        });
    }

    /// Branches to `member_b` when the boxed value `var` is `variant`: the
    /// atom itself, or a tuple of its arity whose field 0 is its tag.
    fn branch_when_boxed_is(
        &mut self,
        ctx: &mut NativeFnCtx,
        var: Var,
        variant: &LaneVariant,
        member_b: BlockId,
        next_b: BlockId,
    ) -> Result<(), FatalError> {
        if variant.arity == 0 {
            self.branch_on_tag(ctx, var, variant, member_b, next_b);
            return Ok(());
        }
        let (arity_ok, _) = ctx.emit_let(Prim::RuntimeTypeTest(
            var,
            Box::new(RuntimeTypePredicate::tuple_arity(variant.arity)),
        ));
        let tagged_b = ctx.builder.block(vec![]);
        ctx.set_term(Term::If {
            cond: arity_ok,
            then_b: tagged_b,
            else_b: next_b,
            origin: BranchOrigin::ClauseDispatch,
        });
        ctx.current_block = tagged_b;
        let (head, _) = ctx.emit_let(Prim::TupleField(var, 0));
        self.branch_on_tag(ctx, head, variant, member_b, next_b);
        Ok(())
    }

    /// Ends a member's block with a jump that hands its lanes to `done_b`.
    fn hand_member_lanes(
        &mut self,
        ctx: &mut NativeFnCtx,
        executable: &BackendExecutable,
        fields: &[NativeBoundValue],
        layouts: &[TransportLayout],
        done_b: BlockId,
    ) -> Result<(), FatalError> {
        let mut member_lanes = Vec::new();
        self.push_member_lanes(ctx, executable, fields, layouts, &mut member_lanes)?;
        ctx.set_term(Term::Goto(done_b, member_lanes));
        Ok(())
    }

    /// The lanes of one member: its fields in the layouts they share with the
    /// union, then a filler for each field it does not have.
    fn push_member_lanes(
        &mut self,
        ctx: &mut NativeFnCtx,
        executable: &BackendExecutable,
        fields: &[NativeBoundValue],
        layouts: &[TransportLayout],
        lanes: &mut Vec<Var>,
    ) -> Result<(), FatalError> {
        for (index, &layout) in layouts.iter().enumerate() {
            match fields.get(index) {
                Some(field) => self.encode_transport_layout(ctx, executable, None, field, layout, lanes)?,
                None => self.filler_lanes(ctx, layout, lanes),
            }
        }
        Ok(())
    }

    /// What a member that has no such field stores in the lanes of the
    /// field's layout: a value of each physical lane's kind, whatever the
    /// lane's type says (a reference lane holds the nil word). Every reader of
    /// a union's lanes tests the tag before it reads a field, so the filler is
    /// never read as a value.
    fn filler_lanes(&mut self, ctx: &mut NativeFnCtx, layout: TransportLayout, lanes: &mut Vec<Var>) {
        for physical in self.world.layout_physical_lanes(layout) {
            let repr = match physical.source {
                PhysicalLaneSource::Carrier => AbiValueRepr::ValueRef,
                PhysicalLaneSource::Structural => AbiValueRepr::for_ty(self.world, self.world.lane(physical.lane).ty),
            };
            let filler = match repr {
                AbiValueRepr::RawInt => GroundValue::Int(0),
                AbiValueRepr::RawF64 => GroundValue::Float(0f64.to_bits()),
                AbiValueRepr::RawAtom => GroundValue::Atom("nil".to_string()),
                _ => GroundValue::Nil,
            };
            lanes.push(self.ground_var(ctx, &filler));
        }
    }

    /// Whether a value held whole is one of several union members, which
    /// only asking it at run time tells apart.
    fn is_boxed_union(
        &mut self,
        ctx: &NativeFnCtx,
        executable: &BackendExecutable,
        value_id: Option<ValueId>,
        var: Var,
    ) -> bool {
        self.held_type(ctx, executable, value_id, var)
            .is_some_and(|ty| self.world.types_mut().lane_union(&ty).is_some())
    }

    fn held_type(
        &self,
        ctx: &NativeFnCtx,
        executable: &BackendExecutable,
        value_id: Option<ValueId>,
        var: Var,
    ) -> Option<Ty> {
        value_id
            .and_then(|value_id| executable.abi.materialized.value_types.get(&value_id).copied())
            .or_else(|| ctx.value_types.get(&var).copied())
    }

    /// The fields of the one member a value is, in the order the union lays
    /// them: the lanes of a tuple held as lanes, the fields read off a tuple
    /// held whole, or the atom itself for a bare atom.
    fn member_fields(
        &mut self,
        ctx: &mut NativeFnCtx,
        executable: &BackendExecutable,
        value_id: Option<ValueId>,
        value: &NativeBoundValue,
    ) -> Result<Vec<NativeBoundValue>, FatalError> {
        match value {
            NativeBoundValue::Transport { shape, lanes } if self.world.shape(*shape).lane_fields().is_some() => {
                self.transport_field_views(*shape, lanes)
            }
            NativeBoundValue::Runtime(var) => {
                let ty = self.held_type(ctx, executable, value_id, *var);
                if let Some(arity) = ty.and_then(|ty| self.world.types().exact_tuple_arity(&ty)) {
                    return Ok((0..arity)
                        .map(|index| NativeBoundValue::Runtime(ctx.emit_let(Prim::TupleField(*var, index as u32)).0))
                        .collect());
                }
                if ty.is_some_and(|ty| !self.world.types().atom_literals(&ty).is_empty()) {
                    return Ok(vec![value.clone()]);
                }
                Err(incomplete_native_program(
                    self.telemetry,
                    self.root_id,
                    format!(
                        "native cannot tell which union member {var:?} of type {} is in {:?}",
                        ty.map_or_else(|| "unknown".to_string(), |ty| self.world.types().display(&ty)),
                        ctx.origin
                    ),
                ))
            }
            NativeBoundValue::Absent | NativeBoundValue::Transport { .. } => Err(FatalError),
        }
    }

    /// The member `variant` built from the fields of a union held as lanes.
    fn build_member(
        &mut self,
        ctx: &mut NativeFnCtx,
        fields: &[NativeBoundValue],
        variant: &LaneVariant,
    ) -> Result<Var, FatalError> {
        if variant.arity == 0 {
            return union_tag_lane(fields);
        }
        let mut vars = Vec::with_capacity(variant.arity);
        for field in &fields[..variant.arity] {
            vars.push(self.materialize_native_value(ctx, None, field)?);
        }
        Ok(ctx.emit_let(Prim::MakeTuple(vars)).0)
    }

    /// Whether the tag lane holds the atom `tag`.
    fn tag_is(&mut self, ctx: &mut NativeFnCtx, tag_lane: Var, tag: &str) -> Var {
        let expected = self.ground_var(ctx, &GroundValue::Atom(tag.to_string()));
        ctx.emit_let(Prim::BinOp(IrBinOp::Identical, tag_lane, expected)).0
    }
}

/// The tag of a union held as lanes: its field 0.
fn union_tag_lane(fields: &[NativeBoundValue]) -> Result<Var, FatalError> {
    fields
        .first()
        .and_then(NativeBoundValue::runtime_word)
        .ok_or(FatalError)
}

/// The fields of the member `variant` read off the boxed value `var`, which
/// the dispatch has proven to be that member.
fn boxed_member_fields(ctx: &mut NativeFnCtx, var: Var, variant: &LaneVariant) -> Vec<NativeBoundValue> {
    if variant.arity == 0 {
        return vec![NativeBoundValue::Runtime(var)];
    }
    (0..variant.arity)
        .map(|index| NativeBoundValue::Runtime(ctx.emit_let(Prim::TupleField(var, index as u32)).0))
        .collect()
}

/// The name of the atom a dispatch constant is, if it is one.
fn dispatch_atom_name(value: &GroundValue) -> Option<&str> {
    use crate::ground_value::DispatchShape;
    match value.as_dispatch_shape()? {
        DispatchShape::Atom(name) => Some(name),
        DispatchShape::Nil => Some("nil"),
        DispatchShape::Bool(true) => Some("true"),
        DispatchShape::Bool(false) => Some("false"),
        _ => None,
    }
}
