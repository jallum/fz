//! Clash folding: a type that repeats itself folds at the point it grew.
//!
//! Van Hentenryck, Cortesi and Le Charlier (PLDI'94): compare a slot's previous
//! iterate with `old ∪ new` node by node, in correspondence. A node CLASHES when
//! its set of principal functors grew; when an ancestor's principal functors
//! already cover it, the type has repeated itself and the clash becomes a back
//! edge to that ancestor, which takes the node's values in. A node whose values
//! were already the ancestor's is a cycle; otherwise it is a replacement, and
//! the ancestor grows by the node. The result is a recursive type.
//!
//! Detection is a read-only walk over interned descriptors. It builds a `Plan`
//! (paths to fold) and interns nothing; only a non-empty plan interns, and then
//! only the nodes on the folded paths. The common case, no clash, leaves the
//! interner untouched.
//!
//! A recursive type met on the walk is already its own fixpoint, so the walk
//! enters only the other members of a node. Growth is judged on those members
//! too, and a recursive member does not count as covering a neighbour: tuple
//! slots gather the members of every rectangle, so a finite tree lying within
//! a recursive tree from another rectangle has still grown in its own.
//!
//! A recursive member that lies within none of its slot's old members is not
//! that fixpoint: it is a new iterate that happens to be recursive, the next
//! rung of a ladder that nests a fresh recursive type each round. When nothing
//! else in the slot is walked, the walk compares it with the old members like
//! any other node, and a member it meets again on its own frame stack is a back
//! edge to that frame.

use std::rc::Rc;

use super::MapKey;
use super::descr::Descr;
use super::{Ty, TypeVarId, Types, is_struct_module_key};
use crate::fast_hash::HashMap;

/// Whether the folded node's values lie inside the ancestor's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClashKind {
    /// The node's values are among the ancestor's: the type came back to it.
    Cycle,
    /// The ancestor covers the node's functors but not all of its values.
    Replace,
}

impl ClashKind {
    pub(crate) fn label(self) -> &'static str {
        match self {
            ClashKind::Cycle => "cycle",
            ClashKind::Replace => "replace",
        }
    }
}

/// One fold that fired: the slot path from the root, and how far up the
/// covering ancestor sits.
#[derive(Clone, Debug)]
pub(crate) struct ClashFold {
    pub path: Vec<u16>,
    pub kind: ClashKind,
    pub ancestor_depth: usize,
}

impl ClashFold {
    /// The slot path from the folded type's root, `.`-separated.
    pub(crate) fn path_label(&self) -> String {
        let slots: Vec<String> = self.path.iter().map(u16::to_string).collect();
        slots.join(".")
    }
}

/// The principal functor of one constructor clause: its kind, plus a tuple's
/// arity and at most one atom tag (the atom its first slot holds), plus a map's
/// key set. An untagged tuple head stands for every tuple of its arity.
#[derive(Clone, PartialEq)]
enum Head {
    Tuple(usize, Option<String>),
    List,
    Resource,
    Map(Vec<MapKey>),
}

/// A node's principal-functor view: the non-constructor part, and per head the
/// children of each slot across every clause with that head.
struct Pf {
    leaf: Descr,
    heads: Vec<(Head, Vec<Vec<Ty>>)>,
}

impl Pf {
    fn of(types: &Types, set: &[Ty]) -> Pf {
        let cx = types.ctx();
        let mut leaf = Descr::none();
        let mut heads: Vec<(Head, Vec<Vec<Ty>>)> = Vec::new();
        for ty in set {
            let d = types.descr(ty);
            let mut l = d.clone();
            l.tuples.clear();
            l.lists.clear();
            l.resources.clear();
            l.maps.clear();
            leaf = leaf.union(cx, &l);
            for conj in &d.tuples {
                for sig in &conj.pos {
                    for head in tuple_heads(types, &sig.elems) {
                        add(&mut heads, head, sig.elems.iter().map(|e| Some(*e)).collect());
                    }
                }
            }
            for conj in &d.lists {
                for sig in &conj.pos {
                    if let Some(cons) = sig.cons {
                        add(&mut heads, Head::List, vec![Some(cons.elem), Some(cons.last)]);
                    }
                }
            }
            for conj in &d.resources {
                for sig in &conj.pos {
                    add(&mut heads, Head::Resource, vec![Some(sig.payload)]);
                }
            }
            for conj in &d.maps {
                for sig in &conj.pos {
                    let head = Head::Map(sig.fields.keys().cloned().collect());
                    let kids = sig
                        .fields
                        .iter()
                        .map(|(k, field)| (!is_struct_module_key(k)).then_some(field.ty))
                        .chain(sig.domains.tys().map(Some))
                        .collect();
                    add(&mut heads, head, kids);
                }
            }
        }
        Pf { leaf, heads }
    }

    fn slots(&self, head: &Head) -> Option<&Vec<Vec<Ty>>> {
        self.heads.iter().find(|(h, _)| h == head).map(|(_, s)| s)
    }

    /// `other`'s principal functors are all among ours. A tagged tuple head is
    /// among ours when we hold it or the untagged head of its arity.
    fn covers(&self, types: &Types, other: &Pf) -> bool {
        let holds = |h: &Head| {
            self.slots(h).is_some()
                || matches!(h, Head::Tuple(arity, _) if self.slots(&Head::Tuple(*arity, None)).is_some())
        };
        other.leaf.is_subtype(types.ctx(), &self.leaf) && other.heads.iter().all(|(h, _)| holds(h))
    }
}

/// The node's principal functors grew past the previous iterate's.
fn grew(types: &Types, old: &Pf, new: &Pf) -> bool {
    !new.leaf.is_subtype(types.ctx(), &old.leaf) || new.heads.iter().any(|(h, _)| old.slots(h).is_none())
}

fn add(heads: &mut Vec<(Head, Vec<Vec<Ty>>)>, head: Head, kids: Vec<Option<Ty>>) {
    if let Some((_, slots)) = heads.iter_mut().find(|(h, _)| *h == head) {
        for (slot, kid) in slots.iter_mut().zip(kids) {
            slot.extend(kid);
        }
    } else {
        heads.push((head, kids.into_iter().map(|k| k.into_iter().collect()).collect()));
    }
}

/// A tuple clause's heads: one per atom its first slot can be, or the single
/// untagged head when the first slot is not a finite set of atoms.
fn tuple_heads(types: &Types, elems: &[Ty]) -> Vec<Head> {
    let arity = elems.len();
    let tags = elems
        .first()
        .and_then(|first| atom_only(types, first))
        .and_then(|first| types.descr(&first).atom_literals());
    match tags {
        Some(tags) => tags.into_iter().map(|tag| Head::Tuple(arity, Some(tag))).collect(),
        None => vec![Head::Tuple(arity, None)],
    }
}

fn atom_only(types: &Types, ty: &Ty) -> Option<Ty> {
    let d = types.descr(ty);
    let atoms_only = d.basic == super::bits::BasicBits::NONE
        && !d.atoms.is_none()
        && !d.atoms.is_any()
        && d.tuples.is_empty()
        && d.lists.is_empty()
        && d.resources.is_empty()
        && d.funcs.is_empty()
        && d.maps.is_empty();
    atoms_only.then_some(*ty)
}

/// What to do at one slot: fold it, or look further down.
#[derive(Clone)]
enum Cut {
    Fold(ClashKind, usize),
    Below(Rc<Plan>),
}

/// Paths to fold, keyed by (head, slot). Empty means no clash.
#[derive(Default)]
struct Plan {
    cuts: Vec<((Head, usize), Cut)>,
}

/// An ancestor frame: the node's joined members and principal functors.
struct Frame {
    members: Vec<Ty>,
    olds: Vec<Ty>,
    pf: Pf,
}

struct Walk<'a> {
    types: &'a Types,
    frames: Vec<Frame>,
    seen: HashMap<(Vec<Ty>, Vec<Ty>, usize), Option<Cut>>,
    path: Vec<u16>,
    folds: Vec<ClashFold>,
}

impl Walk<'_> {
    fn descend(&mut self, olds: &[Ty], news: &[Ty], po: &Pf, pn: &Pf) -> Rc<Plan> {
        let members: Vec<Ty> = olds.iter().chain(news).copied().collect();
        let joined = Pf::of(self.types, &members);
        self.frames.push(Frame {
            members,
            olds: olds.to_vec(),
            pf: joined,
        });
        let mut plan = Plan::default();
        for (head, new_slots) in &pn.heads {
            let Some(old_slots) = po.slots(head) else { continue };
            for (i, (os, ns)) in old_slots.iter().zip(new_slots).enumerate() {
                self.path.push(i as u16);
                if let Some(cut) = self.slot(os, ns) {
                    plan.cuts.push(((head.clone(), i), cut));
                }
                self.path.pop();
            }
        }
        self.frames.pop();
        Rc::new(plan)
    }

    fn slot(&mut self, os: &[Ty], ns: &[Ty]) -> Option<Cut> {
        let types = self.types;
        let live: Vec<Ty> = ns
            .iter()
            .copied()
            .filter(|n| {
                !types.is_empty(n)
                    && !os
                        .iter()
                        .any(|o| !types.is_recursive_member(o) && types.is_subtype(n, o))
            })
            .collect();
        let olds: Vec<Ty> = os.iter().copied().filter(|o| !types.is_empty(o)).collect();
        if live.is_empty() || olds.is_empty() {
            return None;
        }
        let key = (olds, live, self.frames.len());
        if let Some(cut) = self.seen.get(&key).cloned() {
            if let Some(Cut::Fold(kind, depth)) = &cut {
                self.folds.push(ClashFold {
                    path: self.path.clone(),
                    kind: *kind,
                    ancestor_depth: *depth,
                });
            }
            return cut;
        }
        let cut = self.judge(&key.0, &key.1);
        self.seen.insert(key, cut.clone());
        cut
    }

    fn judge(&mut self, olds: &[Ty], live: &[Ty]) -> Option<Cut> {
        let types = self.types;
        let walked = |set: &[Ty]| -> Vec<Ty> {
            set.iter()
                .copied()
                .filter(|ty| !types.is_recursive_member(ty))
                .collect()
        };
        let (walked_olds, walked_live) = (walked(olds), walked(live));
        let repeated = self.repeated_ancestor(live);
        if walked_live.is_empty() && repeated.is_none() {
            return self.judge_grown_recursive(olds, live);
        }
        let (po, pn) = (Pf::of(types, &walked_olds), Pf::of(types, &walked_live));
        if repeated.is_none() && !grew(types, &po, &pn) {
            let sub = self.descend(olds, live, &po, &pn);
            return (!sub.cuts.is_empty()).then_some(Cut::Below(sub));
        }
        let members: Vec<Ty> = olds.iter().chain(live).copied().collect();
        let here = Pf::of(types, &members);
        let depth = match repeated {
            Some(depth) => depth,
            None => self.frames.iter().rposition(|f| f.pf.covers(types, &here))?,
        };
        Some(self.fold_at(&members, depth))
    }

    /// A slot whose only new members are recursive. Those lying within an old
    /// member are already settled; one that lies within none has grown, and is
    /// walked against the old members. Meeting it again on the frame stack is
    /// a back edge to that frame; otherwise its heads decide, as any node's do.
    fn judge_grown_recursive(&mut self, olds: &[Ty], live: &[Ty]) -> Option<Cut> {
        let types = self.types;
        let grown: Vec<Ty> = live
            .iter()
            .copied()
            .filter(|n| types.is_recursive_member(n) && !olds.iter().any(|o| types.is_subtype(n, o)))
            .collect();
        if grown.is_empty() {
            return None;
        }
        let back_edge = self
            .frames
            .iter()
            .rposition(|f| grown.iter().any(|n| f.members.contains(n)));
        if let Some(depth) = back_edge {
            return Some(self.fold_at(live, depth));
        }
        let (po, pn) = (Pf::of(types, olds), Pf::of(types, &grown));
        if !grew(types, &po, &pn) {
            let sub = self.descend(olds, live, &po, &pn);
            return (!sub.cuts.is_empty()).then_some(Cut::Below(sub));
        }
        let members: Vec<Ty> = olds.iter().chain(live).copied().collect();
        let here = Pf::of(types, &members);
        let depth = self.frames.iter().rposition(|f| f.pf.covers(types, &here))?;
        Some(self.fold_at(&members, depth))
    }

    /// Fold `node` into the ancestor frame at `depth`, noting the fold.
    fn fold_at(&mut self, node: &[Ty], depth: usize) -> Cut {
        let kind = self.kind(node, &self.frames[depth].members);
        self.folds.push(ClashFold {
            path: self.path.clone(),
            kind,
            ancestor_depth: depth,
        });
        Cut::Fold(kind, depth)
    }

    /// The innermost ancestor whose previous iterate already holds a recursive
    /// member the slot gains: the slot's type has come back to that ancestor,
    /// whatever its heads say.
    fn repeated_ancestor(&self, live: &[Ty]) -> Option<usize> {
        let types = self.types;
        self.frames.iter().rposition(|f| {
            live.iter()
                .any(|n| types.is_recursive_member(n) && f.olds.iter().any(|o| types.is_subtype(n, o)))
        })
    }

    fn kind(&self, node: &[Ty], ancestor: &[Ty]) -> ClashKind {
        let cx = self.types.ctx();
        let union = |set: &[Ty]| {
            set.iter()
                .fold(Descr::none(), |acc, t| acc.union(cx, self.types.descr(t)))
        };
        if union(node).is_subtype(cx, &union(ancestor)) {
            ClashKind::Cycle
        } else {
            ClashKind::Replace
        }
    }
}

impl Types {
    /// Whether any of `tys` has a tuple, list, resource or map alternative.
    pub(crate) fn any_carries_constructors(&self, tys: &[Ty]) -> bool {
        tys.iter().any(|ty| self.descr(ty).has_constructors())
    }

    /// Take the folds noted since the last drain. Ask
    /// [`World::take_clash_folds`](crate::compiler2::world::World::take_clash_folds):
    /// the drain is the `World`'s to offer, and this is where they are kept.
    pub(crate) fn take_clash_folds(&mut self) -> Vec<ClashFold> {
        std::mem::take(&mut self.clash_folds)
    }

    /// The join `joined` grows into by taking in `contribution`, folded where
    /// it clashes with `joined`. `None` (and nothing interned) when the
    /// contribution cannot make the join climb: it is already inside it, or
    /// it holds no tuple, list, resource or map for a clash to be found in.
    pub(crate) fn clash_fold_join(&mut self, joined: Ty, contribution: Ty) -> Option<Ty> {
        if !self.descr(&contribution).has_constructors() || self.is_subtype(&contribution, &joined) {
            return None;
        }
        let grown = self.union(joined, contribution);
        self.clash_fold(joined, grown)
    }

    /// Fold `new` where it clashes with the previous iterate `old` under an
    /// ancestor that already covers it. `None` (and nothing interned) when no
    /// slot clashes. Each fold that fires is noted for
    /// [`Types::take_clash_folds`].
    pub(crate) fn clash_fold(&mut self, old: Ty, new: Ty) -> Option<Ty> {
        if old == new || !self.descr(&old).has_constructors() || !self.descr(&new).has_constructors() {
            return None;
        }
        if self.is_empty(&old) || self.is_empty(&new) || self.is_subtype(&new, &old) {
            return None;
        }
        let mut walk = Walk {
            types: self,
            frames: Vec::new(),
            seen: HashMap::default(),
            path: Vec::new(),
            folds: Vec::new(),
        };
        let (po, pn) = (Pf::of(walk.types, &[old]), Pf::of(walk.types, &[new]));
        if grew(walk.types, &po, &pn) {
            return None;
        }
        let plan = walk.descend(&[old], &[new], &po, &pn);
        let folds = std::mem::take(&mut walk.folds);
        if plan.cuts.is_empty() {
            return None;
        }
        let folded = self.apply_plan(new, &plan);
        if folded == new {
            return None;
        }
        self.clash_folds.extend(folds);
        Some(folded)
    }

    /// `ty` with every fold in `plan` made a back edge. Each node the plan
    /// rebuilds is an equation; a fold at a slot names the covering
    /// ancestor's equation there and adds the slot's node to it, so the
    /// ancestor holds every value it held and the node's too. Where the node's
    /// values were already the ancestor's (a cycle) that adds nothing.
    fn apply_plan(&mut self, ty: Ty, plan: &Plan) -> Ty {
        let mut equations = Equations::default();
        self.rebuild(ty, plan, &mut Vec::new(), &mut equations);
        let bodies: Vec<Ty> = equations
            .bodies
            .iter()
            .map(|body| body.expect("every rebuilt node has its right-hand side"))
            .collect();
        self.solve_equations(&equations.binders, &bodies)[0]
    }

    /// The binder of the equation for `ty` rebuilt by `plan`, under the
    /// equations of the rebuilt nodes above it, outermost first.
    fn rebuild(&mut self, ty: Ty, plan: &Plan, ancestors: &mut Vec<usize>, equations: &mut Equations) -> Ty {
        let me = equations.binders.len();
        let binder = self.mint_binder();
        equations.binders.push(binder);
        equations.bodies.push(None);
        equations.joined.push(self.none());
        ancestors.push(me);
        let mut d = self.descr(&ty).clone();
        let mut at = |types: &mut Types, heads: &[Head], i: usize, child: Ty| -> Ty {
            let Some(cut) = plan
                .cuts
                .iter()
                .find(|(k, _)| heads.contains(&k.0) && k.1 == i)
                .map(|(_, c)| c)
            else {
                return child;
            };
            match cut {
                Cut::Fold(_, depth) => {
                    let ancestor = ancestors[*depth];
                    equations.joined[ancestor] = types.union(equations.joined[ancestor], child);
                    types.type_var(equations.binders[ancestor])
                }
                Cut::Below(sub) => types.rebuild(child, sub, ancestors, equations),
            }
        };
        for conj in &mut d.tuples {
            for sig in &mut conj.pos {
                let heads = tuple_heads(self, &sig.elems);
                for (i, elem) in sig.elems.iter_mut().enumerate() {
                    *elem = at(self, &heads, i, *elem);
                }
            }
        }
        for conj in &mut d.lists {
            for sig in &mut conj.pos {
                if let Some(cons) = &mut sig.cons {
                    cons.elem = at(self, &[Head::List], 0, cons.elem);
                    cons.last = at(self, &[Head::List], 1, cons.last);
                }
            }
        }
        for conj in &mut d.resources {
            for sig in &mut conj.pos {
                sig.payload = at(self, &[Head::Resource], 0, sig.payload);
            }
        }
        for conj in &mut d.maps {
            for sig in &mut conj.pos {
                let head = [Head::Map(sig.fields.keys().cloned().collect())];
                let named = sig.fields.len();
                for (i, (k, field)) in sig.fields.iter_mut().enumerate() {
                    if !is_struct_module_key(k) {
                        field.ty = at(self, &head, i, field.ty);
                    }
                }
                for (i, ty) in sig.domains.tys_mut().enumerate() {
                    *ty = at(self, &head, named + i, *ty);
                }
            }
        }
        ancestors.pop();
        let rebuilt = self.intern(d);
        let body = self.union(rebuilt, equations.joined[me]);
        equations.bodies[me] = Some(body);
        self.type_var(binder)
    }
}

/// The equations a fold writes: one per rebuilt node, in the order the nodes
/// were entered, with what folds below each have joined into it.
#[derive(Default)]
struct Equations {
    binders: Vec<TypeVarId>,
    bodies: Vec<Option<Ty>>,
    joined: Vec<Ty>,
}

#[cfg(test)]
#[path = "clash_test.rs"]
mod clash_test;
