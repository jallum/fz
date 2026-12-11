use super::lower::{Edge, Value};
use super::stack::ArgumentSlot;
use crate::compiler2::body::{ControlDestination, SubjectOriginRoot, SubjectOwner};
use crate::compiler2::executable_facts::{TransportOrigin, collect_value_origins};
use crate::compiler2::{ControlEntryId, FunctionId, LoweredBody, LoweredStep, LoweredTail, ValueId, ValueMap, World};
use crate::dispatch_matrix::{ComparisonValue, DispatchNode, ProjectionKind, Region};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Debug, PartialEq, Eq)]
struct InputPath {
    slot: ArgumentSlot,
    projections: Vec<ProjectionKind>,
}

struct Carrier<'body> {
    body: &'body LoweredBody,
    origins: ValueMap<TransportOrigin>,
    steps: ValueMap<&'body LoweredStep>,
}

impl<'body> Carrier<'body> {
    fn new(body: &'body LoweredBody) -> Self {
        let LoweredBody::Clauses { entries, .. } = body;
        let mut steps = ValueMap::with_capacity(body.value_count());
        for step in entries.iter().flat_map(|entry| &entry.steps) {
            if let LoweredStep::List { value, .. } = step {
                steps.insert(*value, step);
            }
        }
        Self {
            body,
            origins: collect_value_origins(body, None),
            steps,
        }
    }

    fn path(&self, value: ValueId) -> Option<InputPath> {
        self.origin_path(self.origins.get(&value)?)
    }

    fn origin_path(&self, origin: &TransportOrigin) -> Option<InputPath> {
        match origin {
            TransportOrigin::ExecutableInput(slot) => Some(InputPath {
                slot: ArgumentSlot(*slot),
                projections: Vec::new(),
            }),
            TransportOrigin::LocalValue(value) => self.path(*value),
            TransportOrigin::Projection { source, kind } => {
                let mut path = self.path(*source)?;
                path.projections.push(kind.clone());
                Some(path)
            }
            TransportOrigin::OutcomeSubject { owner, subject } => {
                let (SubjectOriginRoot::Value(root), projections) = self.body.dispatch_subject_origin(*owner, *subject)
                else {
                    return None;
                };
                let mut path = self.path(root)?;
                path.projections.extend(projections.into_iter().cloned());
                Some(path)
            }
            TransportOrigin::Join(origins) => {
                let (first, rest) = origins.split_first()?;
                let direct = self.origin_path(first)?;
                rest.iter()
                    .all(|other| self.origin_path(other).as_ref() == Some(&direct))
                    .then_some(direct)
            }
            _ => None,
        }
    }

    fn spine_sources(
        &self,
        value: ValueId,
        visiting: &mut BTreeSet<ValueId>,
        out: &mut BTreeSet<(ArgumentSlot, isize)>,
        delta: isize,
    ) {
        if !visiting.insert(value) {
            return;
        }
        if let Some(LoweredStep::List {
            items,
            tail: Some(tail),
            ..
        }) = self.steps.get(&value)
        {
            self.spine_sources(*tail, visiting, out, delta + items.len() as isize);
        } else if let Some(origin) = self.origins.get(&value) {
            self.spine_origin(origin, visiting, out, delta);
        }
        visiting.remove(&value);
    }

    fn spine_origin(
        &self,
        origin: &TransportOrigin,
        visiting: &mut BTreeSet<ValueId>,
        out: &mut BTreeSet<(ArgumentSlot, isize)>,
        delta: isize,
    ) {
        match origin {
            TransportOrigin::ExecutableInput(slot) => {
                out.insert((ArgumentSlot(*slot), delta));
            }
            TransportOrigin::LocalValue(value) => self.spine_sources(*value, visiting, out, delta),
            TransportOrigin::Projection {
                source,
                kind: ProjectionKind::ListTail,
            } => self.spine_sources(*source, visiting, out, delta - 1),
            TransportOrigin::OutcomeSubject { owner, subject } => {
                let (SubjectOriginRoot::Value(value), path) = self.body.dispatch_subject_origin(*owner, *subject)
                else {
                    return;
                };
                if path.iter().all(|kind| **kind == ProjectionKind::ListTail) {
                    self.spine_sources(value, visiting, out, delta - path.len() as isize);
                }
            }
            TransportOrigin::Join(children) => {
                for child in children {
                    self.spine_origin(child, visiting, out, delta);
                }
            }
            _ => {}
        }
    }

    fn inspects_head(&self, owner: SubjectOwner, slot: ArgumentSlot) -> bool {
        let plan = self.body.decision_plan(owner);
        plan.graph.nodes.iter().any(|node| {
            let DispatchNode::Test { predicate, .. } = node else {
                return false;
            };
            if !matches!(predicate.region, Region::Equal(ComparisonValue::Const(_))) {
                return false;
            }
            let (SubjectOriginRoot::Value(value), path) = self.body.dispatch_subject_origin(owner, predicate.subject)
            else {
                return false;
            };
            self.path(value).is_some_and(|origin| {
                origin.slot == slot
                    && (origin.projections.contains(&ProjectionKind::ListHead)
                        || path.iter().any(|p| **p == ProjectionKind::ListHead))
            })
        })
    }
}
type Argument = (FunctionId, ArgumentSlot);

pub(super) type SpineEdge = (Argument, Argument, isize);
pub(super) fn body_edges(function: FunctionId, body: &LoweredBody) -> BTreeSet<SpineEdge> {
    let mut edges = BTreeSet::new();
    let LoweredBody::Clauses { entries, .. } = body;
    let carrier = Carrier::new(body);
    for entry in entries {
        let LoweredTail::DirectCall {
            callee,
            args,
            dest: ControlDestination::Return,
            ..
        } = &entry.tail
        else {
            continue;
        };
        let Some(target) = callee.function() else { continue };
        for (position, arg) in args.iter().enumerate() {
            let mut sources = BTreeSet::new();
            carrier.spine_sources(arg.value, &mut BTreeSet::new(), &mut sources, 0);
            edges.extend(
                sources
                    .into_iter()
                    .map(|(slot, delta)| ((function, slot), (target, ArgumentSlot(position)), delta)),
            );
        }
    }
    edges
}

pub(super) fn possible_at_body(function: FunctionId, edges: &BTreeSet<SpineEdge>) -> bool {
    edges.iter().any(|(_, target, _)| target.0 != function)
        || (edges.iter().any(|(_, _, delta)| *delta > 0) && edges.iter().any(|(_, _, delta)| *delta < 0))
}

pub(super) fn spine_components(edges: &BTreeSet<SpineEdge>) -> Vec<BTreeSet<Argument>> {
    let mut successors = BTreeMap::<Argument, Vec<Argument>>::new();
    let mut predecessors = BTreeMap::<Argument, Vec<Argument>>::new();
    let mut pushes = BTreeSet::new();
    for &(source, target, delta) in edges {
        successors.entry(source).or_default().push(target);
        predecessors.entry(target).or_default().push(source);
        if delta > 0 {
            pushes.insert(source);
        }
    }
    let mut components = Vec::new();
    while let Some(root) = pushes.pop_first() {
        let forward = reachable(root, &successors);
        let backward = reachable(root, &predecessors);
        let component = forward.intersection(&backward).copied().collect::<BTreeSet<_>>();
        pushes.retain(|node| !component.contains(node));
        let mut pushes_inside = false;
        let mut pops_inside = false;
        for (source, target, delta) in edges {
            if component.contains(source) && component.contains(target) {
                pushes_inside |= *delta > 0;
                pops_inside |= *delta < 0;
            }
        }
        if pushes_inside && pops_inside {
            components.push(component);
        }
    }
    components
}

fn reachable(root: Argument, neighbors: &BTreeMap<Argument, Vec<Argument>>) -> BTreeSet<Argument> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if seen.insert(node)
            && let Some(next) = neighbors.get(&node)
        {
            pending.extend(next);
        }
    }
    seen
}

/// A payload can grow recursively even when the stack language has already
/// converged. A closed stack would freeze one coordinate of that coupled
/// walk before ordinary analysis can fold the recursively nested payload.
pub(super) fn has_recursive_payload_growth(positions: &BTreeMap<FunctionId, ArgumentSlot>, transfers: &[Edge]) -> bool {
    fn visit(value: &Value, nested: bool, out: &mut BTreeSet<(ArgumentSlot, bool)>) {
        match value {
            Value::Argument(slot) => {
                out.insert((*slot, nested));
            }
            Value::Cons(pair) => {
                visit(&pair.0, true, out);
                visit(&pair.1, nested, out);
            }
            Value::Tuple(items) => {
                for item in items {
                    visit(item, true, out);
                }
            }
            Value::Map(entries) => {
                for (key, item) in entries {
                    visit(key, true, out);
                    visit(item, true, out);
                }
            }
            _ => {}
        }
    }

    let mut successors = BTreeMap::<Argument, Vec<Argument>>::new();
    let mut nests = BTreeSet::new();
    for edge in transfers {
        for (target_slot, operand) in edge.operands.iter().enumerate() {
            if positions[&edge.destination] == ArgumentSlot(target_slot) {
                continue;
            }
            let target = (edge.destination, ArgumentSlot(target_slot));
            let mut arguments = BTreeSet::new();
            visit(operand, false, &mut arguments);
            for (source_slot, nested) in arguments {
                if positions[&edge.source] == source_slot {
                    continue;
                }
                let source = (edge.source, source_slot);
                successors.entry(source).or_default().push(target);
                if nested {
                    nests.insert((source, target));
                }
            }
        }
    }
    nests
        .into_iter()
        .any(|(source, target)| reachable(target, &successors).contains(&source))
}

pub(super) fn input_uses(
    world: &World,
    members: &BTreeMap<FunctionId, ArgumentSlot>,
) -> (BTreeSet<FunctionId>, BTreeSet<ArgumentSlot>) {
    let mut discriminating = BTreeSet::new();
    let mut forwarded: Option<BTreeSet<ArgumentSlot>> = None;
    for (&f, &slot) in members {
        let body = world.lowered_body(f);
        let LoweredBody::Clauses { entries, .. } = &*body;
        let c = Carrier::new(&body);
        let owners = std::iter::once(SubjectOwner::Clause(0)).chain(entries.iter().enumerate().filter_map(|(i, e)| {
            matches!(&e.tail, LoweredTail::Dispatch { .. })
                .then_some(SubjectOwner::Entry(ControlEntryId::from_u32(i as u32)))
        }));
        let tagged = owners.into_iter().any(|owner| c.inspects_head(owner, slot));
        if tagged {
            discriminating.insert(f);
        }
        for entry in entries {
            if let LoweredTail::DirectCall { callee, args, .. } = &entry.tail
                && let Some(t) = callee.function()
                && members.contains_key(&t)
            {
                let fixed = args
                    .iter()
                    .enumerate()
                    .filter(|(i, a)| {
                        c.path(a.value)
                            .is_some_and(|p| p.slot == ArgumentSlot(*i) && p.projections.is_empty())
                    })
                    .map(|(i, _)| ArgumentSlot(i))
                    .collect::<BTreeSet<_>>();
                if let Some(known) = &mut forwarded {
                    known.retain(|x| fixed.contains(x));
                } else {
                    forwarded = Some(fixed);
                }
            }
        }
    }
    (discriminating, forwarded.unwrap_or_default())
}
