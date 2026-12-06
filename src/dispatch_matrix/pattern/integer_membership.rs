use super::*;
use crate::dispatch_matrix::{Subject, SubjectSource};
use fz_runtime::bitstr::BitType;
use smallvec::{SmallVec, smallvec};

pub(super) fn prepare<TypeHandle: Clone + Eq>(
    guards: &mut [PatternGuardExpr<TypeHandle>],
    subjects: &[Subject],
    resolver: &impl PatternResolver<TypeHandle>,
) -> Result<(), PatternDispatchError> {
    if !subjects.iter().any(integer_bit_field) {
        return Ok(());
    }
    let mut builder = MembershipPlans {
        subjects,
        resolver,
        plans: HashMap::default(),
    };
    for expr in guards {
        let members = builder.visit(expr)?;
        builder.materialize(expr, members)?;
    }
    Ok(())
}

struct Members {
    subject: SubjectId,
    values: SmallVec<[i64; 2]>,
}

struct MembershipPlans<'a, TypeHandle, Resolver> {
    subjects: &'a [Subject],
    resolver: &'a Resolver,
    plans: HashMap<Vec<i64>, Rc<PatternGuardDispatch<TypeHandle>>>,
}

impl<TypeHandle: Clone + Eq, Resolver: PatternResolver<TypeHandle>> MembershipPlans<'_, TypeHandle, Resolver> {
    /// A pure subtree contributes its literals to a surrounding disjunction.
    /// At a different operation or a different subject, materialize it in place.
    fn visit(&mut self, expr: &mut PatternGuardExpr<TypeHandle>) -> Result<Option<Members>, PatternDispatchError> {
        use PatternGuardExpr::*;
        match expr {
            Binary { op, lhs, rhs } => {
                let mut left = self.visit(lhs)?;
                let mut right = self.visit(rhs)?;
                if *op == PatternGuardBinOp::Or
                    && let (Some(a), Some(b)) = (&mut left, &mut right)
                    && a.subject == b.subject
                {
                    if a.values.len() < b.values.len() {
                        std::mem::swap(a, b);
                    }
                    a.values.extend(b.values.drain(..));
                    return Ok(left);
                }
                self.materialize(lhs, left)?;
                self.materialize(rhs, right)?;
            }
            Unary { expr, .. } => {
                let members = self.visit(expr)?;
                self.materialize(expr, members)?;
            }
            Dispatch { inputs, dispatch, .. } if dispatch.integer_identity => {
                if let [Subject(read), Const(GroundValue::Int(value))] | [Const(GroundValue::Int(value)), Subject(read)] =
                    inputs.as_slice()
                    && integer_bit_field(&self.subjects[read.0 as usize])
                {
                    return Ok(Some(Members {
                        subject: *read,
                        values: smallvec![*value],
                    }));
                }
            }
            _ => {}
        }
        Ok(None)
    }

    fn materialize(
        &mut self,
        expr: &mut PatternGuardExpr<TypeHandle>,
        members: Option<Members>,
    ) -> Result<(), PatternDispatchError> {
        let Some(Members { subject, values }) = members.filter(|group| group.values.len() > 1) else {
            return Ok(());
        };
        let mut values = values.into_vec();
        values.sort_unstable();
        values.dedup();
        let dispatch = match self.plans.entry(values) {
            std::collections::hash_map::Entry::Occupied(entry) => Rc::clone(entry.get()),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let dispatch = Rc::new(membership(entry.key(), self.resolver)?);
                Rc::clone(entry.insert(dispatch))
            }
        };
        *expr = PatternGuardExpr::Dispatch {
            inputs: vec![PatternGuardExpr::Subject(subject)],
            prepared: Vec::new(),
            dispatch,
        };
        Ok(())
    }
}

fn integer_bit_field(subject: &Subject) -> bool {
    matches!(&subject.source, SubjectSource::Projection(projection)
        if matches!(&projection.kind, ProjectionKind::BitstringField(field)
            if field.spec.kind == BitType::Integer))
}

fn membership<TypeHandle: Clone + Eq>(
    values: &[i64],
    resolver: &impl PatternResolver<TypeHandle>,
) -> Result<PatternGuardDispatch<TypeHandle>, PatternDispatchError> {
    let patterns = SourcePatternRows::lexical(1, Vec::new());
    let mut producer = PatternDispatchProducer::new(1, &patterns.prematch, None, patterns.rows.iter(), false)
        .map_err(PatternDispatchError::SourcePattern)?;
    let subject = producer.guard_subject;
    let yes = producer.builder.add_outcome(OutcomeMultiplicity::Shared);
    let no = producer.builder.add_outcome(OutcomeMultiplicity::Unique);
    for &value in values {
        producer
            .builder
            .add_arm_questions(
                vec![RegionQuestion::new(RegionPredicate::new(
                    subject,
                    Region::Equal(ComparisonValue::Const(GroundValue::Int(value))),
                ))],
                EdgeEvidence::empty(),
                yes,
            )
            .map_err(PatternDispatchError::MatrixBuild)?;
    }
    producer
        .builder
        .add_arm_questions(Vec::new(), EdgeEvidence::empty(), no)
        .map_err(PatternDispatchError::MatrixBuild)?;
    for body_id in 0..2 {
        producer.outcomes.push(PatternDispatchOutcome {
            body_id,
            bindings: Vec::new(),
            span: Span::DUMMY,
        });
    }
    let (plan, facts) = producer.finish(resolver)?;
    Ok(PatternGuardDispatch {
        plan: Box::new(plan),
        bodies: vec![
            PatternGuardExpr::Const(GroundValue::Bool(true)),
            PatternGuardExpr::Const(GroundValue::Bool(false)),
        ],
        body_subjects: Rc::from([]),
        integer_identity: false,
        facts,
    })
}
