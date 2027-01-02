//! Clash folding: a type that repeats itself folds at the point it grew.
//!
//! Van Hentenryck, Cortesi and Le Charlier (PLDI'94): compare a slot's previous
//! iterate with `old ∪ new` node by node, in correspondence. A slot with a
//! live child (a constructor or a leaf alone) that an ancestor's previous
//! iterate already holds, and whose whole value (old and new) lies inside that
//! ancestor's joined members,
//! has repeated the ancestor: it becomes a back edge to it, which takes the
//! slot's values in. A slot value that does not lie wholly inside the ancestor
//! is ordinary growth, and so is a slot that gains only the empty list. A node whose values were already the ancestor's is a
//! cycle; otherwise it is a replacement, and the ancestor grows by the node.
//! The result is a recursive type.
//!
//! Widening can also close a root repeated directly and under a constructor
//! in one tuple, even if a retained alternative blocks a whole-slot return.
//! Only the tuple witnessing both paths gets the paired back edge.
//!
//! A slot that outgrows a recursive member reopens. A reference to a tuple
//! family can first expose a local return through its old fields.
//! On reopening the slot becomes an equation of its own that takes the
//! members' bodies in. The members taken are a cluster. The take-in set (the
//! reopened olds, the members nested in them that mention their container, and
//! the outgrowing live members with their nested members) is closed over every
//! recursive member of the slot that mentions a member of the set, so no
//! partner stays behind holding the replaced binder. If a member the closure
//! adds is not nested inside a taken one, the reopen is refused and the walk
//! descends instead.
//!
//! When several recursive families occupy the slot, a fresh value extending
//! the slot can combine families it overlaps. Scalar fields and disjoint
//! closed recursive members keep their types.
//!
//! Detection is a read-only walk over interned descriptors. It builds a `Plan`
//! (paths to fold) and interns nothing; only a non-empty plan interns, and then
//! only the nodes on the folded paths. The common case, no clash, leaves the
//! interner untouched.
//!
//! A recursive type met on the walk is already its own fixpoint, so the walk
//! enters only the other live members of a node. Growth is judged on those members
//! too, and a recursive member does not absorb a neighbour: tuple
//! slots gather the members of every rectangle, so a finite tree lying within
//! a recursive tree from another rectangle has still grown in its own. A plan
//! below a slot records the children the walk entered. Applying it only there
//! preserves the same slot in alternatives whose children stayed put. Summary
//! lists share the element and terminator slots across their alternatives.
//! A nested back edge that would promote its child into the enclosing equation
//! needs a witness in that particular alternative. An older sibling can hold
//! the child even when it occurs only as a suffix of the alternative being rebuilt.
//! A signed positional tail can exclude a head that the enclosing equation admits.
//! Its back edge then reads the enclosing equation through the tail's positional guard.

use std::rc::Rc;

use super::MapKey;
use super::cell::ConsSig;
use super::descr::Descr;
use super::{Ty, TypeVarId, Types, is_struct_module_key};
use crate::fast_hash::{HashMap, HashSet};

/// Whether the folded node's values lie inside the ancestor's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClashKind {
    /// The node's values are among the ancestor's: the type came back to it.
    Cycle,
    /// The node's values reach beyond the ancestor's, and the ancestor takes them in.
    Replace,
}

impl ClashKind {
    pub fn label(self) -> &'static str {
        match self {
            ClashKind::Cycle => "cycle",
            ClashKind::Replace => "replace",
        }
    }
}

/// One fold that fired: the slot path from the root, and how far up the
/// ancestor the slot returns to sits.
#[derive(Clone, Debug)]
pub struct ClashFold {
    pub path: Vec<u16>,
    pub kind: ClashKind,
    pub ancestor_depth: usize,
}

impl ClashFold {
    /// The slot path from the folded type's root, `.`-separated.
    pub fn path_label(&self) -> String {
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
    Cell(Option<Ty>),
    Resource,
    Map(Vec<MapKey>),
}

/// A node's principal-functor view: the non-constructor part, and per head the
/// children of each slot across every clause with that head.
struct Pf {
    heads: Vec<(Head, Vec<Vec<Ty>>)>,
}

impl Pf {
    fn of(types: &Types, set: &[Ty]) -> Pf {
        let mut heads: Vec<(Head, Vec<Vec<Ty>>)> = Vec::new();
        for ty in set {
            let d = types.descr(ty);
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
                        match cons.tail() {
                            Some(tail) => add(
                                &mut heads,
                                cell_head(types, cons.head()),
                                vec![Some(cons.head()), Some(tail)],
                            ),
                            None => add(&mut heads, Head::List, vec![Some(cons.elem()), Some(cons.last())]),
                        }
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
        Pf { heads }
    }

    /// A retained leaf (for example the tag in {tree, :q}) has no path
    /// back to the equation. It cannot justify descending into a sibling.
    fn extends_tuple_field(&self, old: &Self, types: &Types) -> bool {
        self.heads.iter().any(|(head, slots)| {
            let Head::Tuple(..) = head else { return false };
            let Some(previous) = old.slots(head) else { return false };
            previous.iter().zip(slots).any(|(before, after)| {
                after
                    .iter()
                    .any(|m| before.contains(m) && types.descr(m).has_constructors())
                    && after.iter().any(|m| !before.contains(m))
            })
        })
    }

    fn slots(&self, head: &Head) -> Option<&Vec<Vec<Ty>>> {
        self.heads.iter().find(|(h, _)| h == head).map(|(_, s)| s)
    }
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

fn cell_head(types: &Types, head: Ty) -> Head {
    // A leaf cannot grow a recursive constructor inside it. Its interned
    // identity distinguishes alternative pushes with different suffix paths.
    Head::Cell((!types.descr(&head).has_constructors()).then_some(head))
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
    Fold(ClashKind, usize, Rc<[Ty]>),
    /// Only a tuple containing both a direct and a wrapped use of this root.
    Paired(Ty),
    /// The slot holds a recursive cluster that a live member has outgrown: the
    /// slot becomes an equation of its own, taking every member's body in.
    Reopen(Rc<[Ty]>),
    Below(Rc<Descent>),
}

struct Descent {
    children: Vec<Ty>,
    plan: Plan,
}

enum Reopening {
    Immediate(Vec<Ty>),
    AfterChildren(Vec<Ty>),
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
}

/// A joint input equation can use its root as a back edge only when the
/// observed constructor position received the whole preceding input.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReturnSupport {
    Widen,
    WholeInput,
    Incomplete,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct SlotEvidence {
    paired: bool,
    retained: bool,
}

impl Types {
    fn wraps_root(&self, field: Ty, root: Ty) -> bool {
        field != root && !self.is_recursive_member(&field) && self.mentions(&field, &root)
    }

    fn exposes_partner_leaf(&self, members: &[Ty], olds: &[Ty], live: &[Ty]) -> bool {
        let cx = self.ctx();
        let offered = live
            .iter()
            .chain(olds)
            .fold(Descr::none(), |set, m| set.union(cx, &self.descr(m).scalar_part()));
        members
            .iter()
            .any(|m| !olds.contains(m) && !self.descr(m).scalar_part().is_subtype(cx, &offered))
    }
}

#[derive(PartialEq, Eq, Hash)]
struct SlotKey {
    olds: Vec<Ty>,
    live: Vec<Ty>,
    depth: usize,
    evidence: SlotEvidence,
}

struct Walk<'a> {
    types: &'a Types,
    frames: Vec<Frame>,
    support: ReturnSupport,
    seen: HashMap<SlotKey, Option<Cut>>,
    path: Vec<u16>,
    folds: Vec<ClashFold>,
    empty: Ty,
}

impl Walk<'_> {
    fn descend(&mut self, olds: &[Ty], news: &[Ty], po: &Pf, pn: &Pf) -> Plan {
        let members: Vec<Ty> = olds.iter().chain(news).copied().collect();
        self.frames.push(Frame {
            members,
            olds: olds.to_vec(),
        });
        let mut plan = Plan::default();
        for (head, new_slots) in &pn.heads {
            let Some(old_slots) = po.slots(head) else { continue };
            for (i, (os, ns)) in old_slots.iter().zip(new_slots).enumerate() {
                self.path.push(i as u16);
                if let Some(cut) = self.slot(os, ns, head, new_slots) {
                    plan.cuts.push(((head.clone(), i), cut));
                }
                self.path.pop();
            }
        }
        self.frames.pop();
        plan
    }

    fn slot(&mut self, os: &[Ty], ns: &[Ty], head: &Head, slots: &[Vec<Ty>]) -> Option<Cut> {
        let types = self.types;
        let live: Vec<Ty> = ns
            .iter()
            .copied()
            .filter(|n| {
                !types.is_empty(n)
                    && !os
                        .iter()
                        .any(|o| !types.is_recursive_member(o) && self.holds_but_for_empty(n, o))
            })
            .collect();
        let olds: Vec<Ty> = os.iter().copied().filter(|o| !types.is_empty(o)).collect();
        if live.is_empty() || olds.is_empty() {
            return None;
        }
        let evidence = self.slot_evidence(&olds, &live, ns, head, slots);
        let key = SlotKey {
            olds,
            live,
            depth: self.frames.len(),
            evidence,
        };
        let cut = match self.seen.get(&key) {
            Some(cut) => cut.clone(),
            None => {
                let cut = self.judge(&key.olds, &key.live, evidence);
                self.seen.insert(key, cut.clone());
                cut
            }
        };
        let (kind, ancestor_depth) = match &cut {
            Some(Cut::Fold(kind, depth, _)) => (*kind, *depth),
            Some(Cut::Paired(_)) => (ClashKind::Replace, 0),
            _ => return cut,
        };
        self.folds.push(ClashFold {
            path: self.path.clone(),
            kind,
            ancestor_depth,
        });
        cut
    }

    fn slot_evidence(&self, olds: &[Ty], live: &[Ty], ns: &[Ty], head: &Head, slots: &[Vec<Ty>]) -> SlotEvidence {
        let types = self.types;
        let root = self.frames[0].olds[0];
        // Tuple fields have one entry per clause, in the same order in every slot.
        let paired = self.support == ReturnSupport::Widen
            && matches!(head, Head::Tuple(..))
            && live.contains(&root)
            && live.iter().any(|m| *m != root && olds.contains(m))
            && ns
                .iter()
                .enumerate()
                .any(|(row, &m)| m == root && slots.iter().any(|slot| types.wraps_root(slot[row], root)));
        let parent = self.frames.last().expect("slots belong to a frame");
        let retained = olds
            .iter()
            .any(|m| live.contains(m) && (matches!(head, Head::List) || parent.olds.contains(m)));
        SlotEvidence { paired, retained }
    }

    /// `new` lies inside `old`, or inside `old` together with the empty list.
    fn holds_but_for_empty(&self, new: &Ty, old: &Ty) -> bool {
        let types = self.types;
        let cx = types.ctx();
        let with_empty = types.descr(old).union(cx, types.descr(&self.empty));
        types.is_subtype(new, old) || types.descr(new).is_subtype(cx, &with_empty)
    }

    /// The innermost ancestor frame whose old members hold a live child of
    /// the slot, and whose joined members hold the whole slot value.
    fn returned_ancestor(&self, olds: &[Ty], live: &[Ty]) -> Option<usize> {
        let types = self.types;
        self.frames.iter().rposition(|f| {
            let returned = live.iter().any(|n| f.olds.iter().any(|o| types.is_subtype(n, o)));
            returned
                && olds
                    .iter()
                    .chain(live)
                    .all(|n| f.members.iter().any(|m| types.is_subtype(n, m)))
        })
    }

    fn judge(&mut self, olds: &[Ty], live: &[Ty], evidence: SlotEvidence) -> Option<Cut> {
        let types = self.types;
        if let Some(depth) = self.returned_ancestor(olds, live) {
            let members: Vec<Ty> = olds.iter().chain(live).copied().collect();
            if self.support == ReturnSupport::WholeInput
                && (depth != 0 || self.frames[depth].olds.iter().any(types.outside_slot(&members)))
            {
                self.support = ReturnSupport::Incomplete;
            }
            let kind = if members.iter().any(types.outside_slot(&self.frames[depth].members)) {
                ClashKind::Replace
            } else {
                ClashKind::Cycle
            };
            return Some(Cut::Fold(kind, depth, self.frames[depth].olds.as_slice().into()));
        }
        if evidence.paired {
            return Some(Cut::Paired(self.frames[0].olds[0]));
        }
        let after_children = match types.reopened_cluster(olds, live) {
            Some(Reopening::Immediate(members)) => return Some(self.reopen(members)),
            Some(Reopening::AfterChildren(members)) => Some(members),
            None => None,
        };
        let walked = |set: &[Ty]| -> Vec<Ty> {
            set.iter()
                .copied()
                .filter(|ty| !types.is_recursive_member(ty))
                .collect()
        };
        let children = walked(live);
        // A mention alone may pull in partners beyond this slot or collapse
        // growth in different tuple fields. Look for a local return through
        // the old equations before widening them.
        // The live side still descends only through nonrecursive members.
        let po = if after_children.is_some() {
            Pf::of(types, olds)
        } else {
            Pf::of(types, &walked(olds))
        };
        let pn = Pf::of(types, &children);
        if let Some(members) = after_children.as_ref()
            && !evidence.retained
            && !olds
                .iter()
                .any(|m| live.contains(m) && live.iter().all(|n| types.is_subtype(n, m)))
            && !pn.extends_tuple_field(&po, types)
            && !types.exposes_partner_leaf(members, olds, live)
        {
            return after_children.map(|members| self.reopen(members));
        }
        let plan = self.descend(olds, live, &po, &pn);
        if plan.cuts.is_empty() {
            return after_children.map(|members| self.reopen(members));
        }
        Some(Cut::Below(Rc::new(Descent { children, plan })))
    }

    fn reopen(&mut self, members: Vec<Ty>) -> Cut {
        if self.support == ReturnSupport::WholeInput {
            self.support = ReturnSupport::Incomplete;
        }
        self.folds.push(ClashFold {
            path: self.path.clone(),
            kind: ClashKind::Replace,
            ancestor_depth: self.frames.len(),
        });
        Cut::Reopen(members.into())
    }
}

impl Types {
    /// The members a reopen replaces when the whole cluster they belong to is replaced.
    /// A reference can justify reopening off-slot partners after the walk has
    /// checked for a return inside the slot. Growth of a family at the slot
    /// can reopen them immediately.
    fn reopened_cluster(&self, olds: &[Ty], live: &[Ty]) -> Option<Reopening> {
        let mut families = Vec::new();
        insert_all(
            &mut families,
            olds.iter().copied().filter(|o| self.is_recursive_member(o)),
        );
        if families.is_empty() || !self.no_new_head_among(olds, live) {
            return None;
        }
        let mut outside = self.outside_slot(olds);
        let mut taken = Vec::new();
        let mut grows_family = false;
        for new in live {
            let fresh = families.len() > 1 && outside(new);
            for old in families.iter().filter(|old| *old != new) {
                let shares_family = self.outgrows(new, old) || (fresh && !self.is_disjoint(old, new));
                if shares_family || self.mentions(new, old) {
                    insert_all(&mut taken, [*old]);
                    grows_family |= shares_family;
                    if shares_family && self.is_recursive_member(new) {
                        insert_all(&mut taken, [*new]);
                    }
                }
            }
        }
        if taken.is_empty() {
            return None;
        }
        let has_tuple_fields = taken.iter().any(|member| !self.descr(member).tuples.is_empty());
        for i in 0..taken.len() {
            let nested = self.nested_cuts(&taken[i]);
            insert_all(&mut taken, nested);
        }
        let mut members = self.close_under_partners(olds, live, taken)?;
        let at_slot = |m: &Ty| olds.contains(m) || live.contains(m);
        if members.iter().any(|m| at_slot(m) && self.has_constructed_prefix(m)) {
            // A nested frame member can describe its suffix. Its binder still names that suffix.
            members.retain(at_slot);
        }
        if !grows_family && has_tuple_fields {
            Some(Reopening::AfterChildren(members))
        } else {
            Some(Reopening::Immediate(members))
        }
    }

    /// `taken` plus every recursive member of the slot that mentions a member of the set, to a
    /// fixed point. `None` when an added member is not nested inside a taken one: replacing the
    /// set would leave a partner behind, holding the old binder.
    fn close_under_partners(&self, olds: &[Ty], live: &[Ty], taken: Vec<Ty>) -> Option<Vec<Ty>> {
        let mut pool = Vec::new();
        for t in olds.iter().chain(live) {
            if self.is_recursive_member(t) {
                insert_all(&mut pool, [*t]);
            }
            insert_all(&mut pool, self.nested_members(t));
        }
        let mut inside = taken.clone();
        for t in &taken {
            insert_all(&mut inside, self.nested_members(t));
        }
        let mut closed = taken;
        while let Some(partner) = pool
            .iter()
            .find(|p| !closed.contains(p) && closed.iter().any(|s| self.mentions(p, s)))
            .copied()
        {
            if !inside.contains(&partner) {
                return None;
            }
            closed.push(partner);
        }
        Some(closed)
    }

    /// `n` is a recursive member that strictly contains `o`.
    fn outgrows(&self, n: &Ty, o: &Ty) -> bool {
        self.is_recursive_member(n) && self.is_subtype(o, n) && !self.is_subtype(n, o)
    }

    /// The recursive members nested inside `x` that mention `x`.
    fn nested_cuts(&self, x: &Ty) -> Vec<Ty> {
        let mut nested = self.nested_members(x);
        nested.retain(|m| self.mentions(m, x));
        nested
    }

    /// Every principal functor the fresh `live` members hold is one the slot's olds hold together.
    fn no_new_head_among(&self, olds: &[Ty], live: &[Ty]) -> bool {
        let own = Pf::of(self, olds);
        let fresh: Vec<Ty> = live.iter().copied().filter(|n| !olds.contains(n)).collect();
        Pf::of(self, &fresh).heads.iter().all(|(h, _)| own.slots(h).is_some())
    }

    /// Test each alternative against the same previous slot. Building its union
    /// is only necessary for a value whose ordinal is new.
    fn outside_slot<'a>(&'a self, old: &'a [Ty]) -> impl FnMut(&Ty) -> bool + 'a {
        let cx = self.ctx();
        let mut previous = None;
        move |value| {
            !old.contains(value)
                && !self.descr(value).is_subtype(
                    cx,
                    previous
                        .get_or_insert_with(|| old.iter().fold(Descr::none(), |acc, t| acc.union(cx, self.descr(t)))),
                )
        }
    }
}

/// Push each of `tys` not already in `set`.
fn insert_all(set: &mut Vec<Ty>, tys: impl IntoIterator<Item = Ty>) {
    for ty in tys {
        if !set.contains(&ty) {
            set.push(ty);
        }
    }
}

impl Types {
    /// Every recursive member lying inside `ty` other than `ty`.
    pub(super) fn nested_members(&self, ty: &Ty) -> Vec<Ty> {
        let mut seen = HashSet::default();
        let mut stack: Vec<Ty> = self.descr(ty).children().map(|(c, _)| c).collect();
        let mut found = Vec::new();
        while let Some(t) = stack.pop() {
            if t == *ty || !seen.insert(t) {
                continue;
            }
            if self.is_recursive_member(&t) {
                found.push(t);
            }
            stack.extend(self.descr(&t).children().map(|(c, _)| c));
        }
        found
    }

    /// `ty` reaches `member` without passing through another recursive member.
    pub(super) fn mentions(&self, ty: &Ty, member: &Ty) -> bool {
        self.reaches(
            vec![*ty],
            |t| t == *member,
            |t| t == *ty || !self.is_recursive_member(&t),
        )
    }

    /// Some type reachable from `start` satisfies `hit`, walking only through types that satisfy `enter`.
    fn reaches(&self, start: Vec<Ty>, hit: impl Fn(Ty) -> bool, enter: impl Fn(Ty) -> bool) -> bool {
        let mut seen = HashSet::default();
        let mut stack = start;
        while let Some(t) = stack.pop() {
            if hit(t) {
                return true;
            }
            if seen.insert(t) && enter(t) {
                stack.extend(self.descr(&t).children().map(|(c, _)| c));
            }
        }
        false
    }

    /// `ty` with every occurrence of `members` replaced by `var`; `open` keeps `ty`'s own top node.
    fn replace_members(&mut self, ty: Ty, replacements: &[(Ty, Ty)], open: bool) -> Ty {
        if !open {
            if let Some((_, reference)) = replacements.iter().find(|(member, _)| *member == ty) {
                return *reference;
            }
            if self.is_recursive_member(&ty) {
                return ty;
            }
        }
        let mut d = self.descr(&ty).clone();
        d.map_children(&mut |child, _| self.replace_members(child, replacements, false));
        self.refold_cells(&mut d);
        self.intern(d)
    }

    /// A cell's elements and terminator are read from its head and tail, so
    /// a cell whose tail was replaced reads them again. Kept as they were,
    /// they would still describe the old tail: a cell ending in a binder
    /// would claim the elements and `[]` of the member it replaced.
    fn refold_cells(&mut self, d: &mut Descr) {
        for conj in &mut d.lists {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                if let Some(cons) = sig.cons
                    && let Some(tail) = cons.tail()
                {
                    sig.cons = Some(ConsSig::exact(self, cons.head(), tail));
                }
            }
        }
    }

    fn positional_guard(&mut self, member: Ty) -> Option<Ty> {
        if !self.has_constructed_prefix(&member) || !self.descr(&member).is_pure_list_family() {
            return None;
        }
        let head = self.list_head_type(&member);
        let any = self.any();
        let nonempty = self.cons_cell(head, any);
        let nil = self.empty_list();
        Some(if self.is_disjoint(&member, &nil) {
            nonempty
        } else {
            self.union(nil, nonempty)
        })
    }
}

impl Types {
    /// Whether any of `tys` has a tuple, list, resource or map alternative.
    pub fn any_carries_constructors(&self, tys: &[Ty]) -> bool {
        tys.iter().any(|ty| self.descr(ty).has_constructors())
    }

    /// Take the folds noted since the last drain. Ask
    /// the compiler’s `World::take_clash_folds`:
    /// the drain is the `World`'s to offer, and this is where they are kept.
    pub fn take_clash_folds(&mut self) -> Vec<ClashFold> {
        std::mem::take(&mut self.clash_folds)
    }

    /// The join `joined` grows into by taking in `contribution`, folded where
    /// it clashes with `joined`. An applied fold can return that same grown
    /// join, which can still be wider than `contribution`. A contribution
    /// already covered by `joined` cannot make it climb.
    pub fn clash_fold_join(&mut self, joined: Ty, contribution: Ty) -> Option<Ty> {
        if !self.descr(&contribution).has_constructors() || self.is_subtype(&contribution, &joined) {
            return None;
        }
        let grown = self.union(joined, contribution);
        self.clash_fold(joined, grown)
    }

    /// Fold `new` where it clashes with the previous iterate `old` under an
    /// ancestor that already holds its whole value. An applied fold can
    /// rediscover `new` as the solution. Each fold that fires is noted for
    /// [`Types::take_clash_folds`].
    pub fn clash_fold(&mut self, old: Ty, new: Ty) -> Option<Ty> {
        if old == new || !self.descr(&old).has_constructors() || !self.descr(&new).has_constructors() {
            return None;
        }
        // A stored tail is a constructor coordinate. Flattening it here
        // would allow the cycle to return between the fields of one push.
        if self.ctx().attrs(&new).has_exact_tail() {
            return self.fold_clash(old, new, ReturnSupport::Widen);
        }
        // A recursive type climbs along its spine, and a head kept apart there
        // is a second channel the climb never closes: the walk sees the cells
        // alone, and a recursive iterate is kept without heads, folded or not.
        // So is an iterate that grew only in its heads. Any other type stops
        // growing on its own and keeps its heads.
        let recursive = self.carries_recursion(&old) || self.carries_recursion(&new);
        let (old, flat) = (self.forget_list_heads(&old), self.forget_list_heads(&new));
        self.fold_clash(old, flat, ReturnSupport::Widen)
            .or_else(|| ((recursive || old == flat) && flat != new).then_some(flat))
    }

    fn carries_recursion(&self, ty: &Ty) -> bool {
        self.is_recursive_member(ty) || !self.nested_members(ty).is_empty()
    }

    /// Close simultaneous input constructors over a shared domain. Every
    /// proposed back edge must return to the root and include every old
    /// alternative there. A branch restricted to a proper subset supplies
    /// its own evidence and cannot justify closing over its siblings.
    pub fn fold_joint_input(&mut self, previous: Ty, offered: Ty) -> Option<Ty> {
        if !self.descr(&previous).has_constructors() || !self.descr(&offered).has_constructors() {
            return None;
        }
        let next = self.union(previous, offered);
        self.fold_clash(previous, next, ReturnSupport::WholeInput)
    }

    fn fold_clash(&mut self, old: Ty, new: Ty, support: ReturnSupport) -> Option<Ty> {
        if self.is_empty(&old) || self.is_empty(&new) || self.is_subtype(&new, &old) {
            return None;
        }
        let empty = self.empty_list();
        let mut walk = Walk {
            types: self,
            frames: Vec::new(),
            support,
            seen: HashMap::default(),
            path: Vec::new(),
            folds: Vec::new(),
            empty,
        };
        let (po, pn) = (Pf::of(walk.types, &[old]), Pf::of(walk.types, &[new]));
        let plan = walk.descend(&[old], &[new], &po, &pn);
        let folds = std::mem::take(&mut walk.folds);
        if plan.cuts.is_empty() || walk.support == ReturnSupport::Incomplete {
            return None;
        }
        let folded = self.apply_plan(new, &plan)?;
        self.clash_folds.extend(folds);
        Some(folded)
    }

    /// The clash walk treats the element across list alternatives as one growing slot.
    /// Publish that slot once, with all the endings its alternatives admitted.
    /// A subtracted family still needs its own head/tail constraints.
    fn join_folded_list_elements(&mut self, d: &mut Descr) {
        if d.lists.len() < 2 {
            return;
        }
        let Some(mut sigs) = super::axis::plain_sigs(&d.lists) else {
            return;
        };
        sigs.retain(|sig| sig.cons.is_none_or(|cons| cons.tail().is_none()));
        if sigs.len() < 2 {
            return;
        }
        let empty = sigs.iter().any(|sig| sig.empty);
        let mut elem = self.none();
        let mut last = self.none();
        for cons in sigs.into_iter().filter_map(|sig| sig.cons) {
            elem = self.union(elem, cons.elem());
            last = self.union(last, cons.last());
        }
        let summary = if empty {
            Descr::list_of(elem, last)
        } else {
            Descr::non_empty_list_of(elem, last)
        };
        d.lists.retain(|clause| clause.has_exact_tail());
        d.lists.extend(summary.lists);
    }

    /// `ty` with every fold in `plan` made a back edge. Each node the plan
    /// rebuilds is an equation; a fold at a slot names the returned-to
    /// ancestor's equation there and adds the slot's node to it, so the
    /// ancestor holds every value it held and the node's too. An applied
    /// equation can name the existing widened type. Its result still lets
    /// callers publish the closed family in place of a narrower contribution.
    fn apply_plan(&mut self, ty: Ty, plan: &Plan) -> Option<Ty> {
        let mut equations = Equations::default();
        let root = self.rebuild(ty, plan, &mut Vec::new(), &mut equations);
        if !self.has_vars(&root) {
            return (root != ty).then_some(root);
        }
        for projection in std::mem::take(&mut equations.projections_in_creation_order) {
            let body = equations.bodies[projection.parent].expect("a projection reads its completed equation");
            equations.bodies[projection.index] = Some(self.intersect(body, projection.guard));
        }
        let bodies: Vec<Ty> = equations
            .bodies
            .iter()
            .map(|body| body.expect("every rebuilt node has its right-hand side"))
            .collect();
        Some(self.solve_equations(&equations.binders, &bodies)[0])
    }

    /// The binder of the equation for `ty` rebuilt by `plan`, under the
    /// equations of the rebuilt nodes above it, outermost first.
    fn rebuild(&mut self, ty: Ty, plan: &Plan, ancestors: &mut Vec<(usize, Ty)>, equations: &mut Equations) -> Ty {
        let (me, reference) = equations.bind(self);
        ancestors.push((me, ty));
        let mut d = self.descr(&ty).clone();
        let paired_root = plan.cuts.iter().find_map(|(_, cut)| match cut {
            Cut::Paired(root) => Some(*root),
            _ => None,
        });
        let mut at = |types: &mut Types, heads: &[Head], i: usize, child: Ty, paired: bool| -> Ty {
            let Some(cut) = plan
                .cuts
                .iter()
                .find(|(k, _)| heads.contains(&k.0) && k.1 == i)
                .map(|(_, c)| c)
            else {
                return child;
            };
            match cut {
                Cut::Paired(root) => {
                    if !paired || child != *root {
                        return child;
                    }
                    let ancestor = ancestors[0].0;
                    equations.joined[ancestor] = types.union(equations.joined[ancestor], child);
                    types.type_var(equations.binders[ancestor])
                }
                Cut::Fold(_, depth, olds) => {
                    let (ancestor, target) = ancestors[*depth];
                    let inside =
                        types.descr(&child).has_constructors() && olds.iter().any(|o| types.is_subtype(&child, o));
                    // The root owns the whole iterate. A nested equation owns one alternative.
                    if inside && *depth != 0 && !types.is_subtype(&child, &target) {
                        return child;
                    }
                    let var = if matches!(heads, [Head::Cell(_)])
                        && i == 1
                        && types.descr(&child).lists.iter().any(|clause| !clause.neg.is_empty())
                        && let Some(guard) = types.positional_guard(child)
                        && !types.is_subtype(&target, &guard)
                    {
                        equations.projected_reference(types, ancestor, guard)
                    } else {
                        types.type_var(equations.binders[ancestor])
                    };
                    if !inside {
                        return types.union(child, var);
                    }
                    equations.joined[ancestor] = types.union(equations.joined[ancestor], child);
                    var
                }
                Cut::Reopen(members) => {
                    if !types.descr(&child).has_constructors()
                        || (types.is_recursive_member(&child)
                            && members.iter().all(|member| types.is_disjoint(&child, member)))
                    {
                        return child;
                    }
                    equations.reopen(types, child, members)
                }
                Cut::Below(descent) if heads.contains(&Head::List) || descent.children.contains(&child) => {
                    types.rebuild(child, &descent.plan, ancestors, equations)
                }
                Cut::Below(_) => child,
            }
        };
        for conj in &mut d.tuples {
            for sig in &mut conj.pos {
                let heads = tuple_heads(self, &sig.elems);
                let paired =
                    paired_root.is_some_and(|root| sig.elems.iter().any(|&field| self.wraps_root(field, root)));
                for (i, elem) in sig.elems.iter_mut().enumerate() {
                    *elem = at(self, &heads, i, *elem, paired);
                }
            }
        }
        let mut at = |types: &mut Types, heads: &[Head], i, child| at(types, heads, i, child, false);
        for conj in &mut d.lists {
            for sig in &mut conj.pos {
                if let Some(cons) = &mut sig.cons {
                    if let Some(previous) = cons.tail() {
                        let cell = [cell_head(self, cons.head())];
                        let head = at(self, &cell, 0, cons.head());
                        let tail = at(self, &cell, 1, previous);
                        if head != cons.head() || tail != previous {
                            *cons = ConsSig::exact(self, head, tail);
                        }
                        continue;
                    }
                    let elem = at(self, &[Head::List], 0, cons.elem());
                    let last = at(self, &[Head::List], 1, cons.last());
                    *cons = ConsSig::homogeneous(elem, last);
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
        if plan.cuts.iter().any(|(slot, _)| *slot == (Head::List, 0)) {
            self.join_folded_list_elements(&mut d);
        }
        let rebuilt = self.intern(d);
        let body = self.union(rebuilt, equations.joined[me]);
        equations.bodies[me] = Some(body);
        if self.has_vars(&body) { reference } else { body }
    }
}

/// The equations a fold writes: one per rebuilt node, in the order the nodes
/// were entered, with what folds below each have joined into it.
#[derive(Default)]
struct Equations {
    binders: Vec<TypeVarId>,
    bodies: Vec<Option<Ty>>,
    joined: Vec<Ty>,
    projections: HashMap<(usize, Ty), usize>,
    projections_in_creation_order: Vec<Projection>,
    reopened: HashMap<(Rc<[Ty]>, Option<Ty>), Ty>,
}

/// The equation at `index` is the part of the equation at `parent` that `guard` admits.
struct Projection {
    parent: usize,
    guard: Ty,
    index: usize,
}

impl Equations {
    fn bind(&mut self, types: &mut Types) -> (usize, Ty) {
        let index = self.binders.len();
        let binder = types.mint_binder();
        self.binders.push(binder);
        self.bodies.push(None);
        self.joined.push(types.none());
        (index, types.type_var(binder))
    }

    /// A nested use names just the part of the reopened family its position admits.
    fn projected_reference(&mut self, types: &mut Types, parent: usize, guard: Ty) -> Ty {
        if let Some(&index) = self.projections.get(&(parent, guard)) {
            return types.type_var(self.binders[index]);
        }
        let (index, reference) = self.bind(types);
        self.projections.insert((parent, guard), index);
        self.projections_in_creation_order
            .push(Projection { parent, guard, index });
        reference
    }

    fn reopen(&mut self, types: &mut Types, child: Ty, members: &Rc<[Ty]>) -> Ty {
        let extra = (!members.contains(&child)).then_some(child);
        let key = (Rc::clone(members), extra);
        if let Some(reference) = self.reopened.get(&key) {
            return *reference;
        }
        let (index, whole) = self.bind(types);
        let replacements: Vec<_> = members
            .iter()
            .map(|&member| {
                let mut other_members = members.iter().copied().chain(extra).filter(|&m| m != member);
                let reference = match types.positional_guard(member) {
                    Some(guard) if other_members.any(|m| !types.is_subtype(&m, &guard)) => {
                        self.projected_reference(types, index, guard)
                    }
                    _ => whole,
                };
                (member, reference)
            })
            .collect();
        let mut body = extra.map_or(types.none(), |ty| types.replace_members(ty, &replacements, false));
        for &member in members.iter() {
            let opened = types.replace_members(member, &replacements, true);
            body = types.union(body, opened);
        }
        self.bodies[index] = Some(body);
        if extra.is_none()
            && types
                .interner
                .recursion
                .member_key(child)
                .is_some_and(|(family, _)| family.len() == 1)
            && !types.ctx().attrs(&child).has_exact_tail()
            && replacements.iter().all(|(_, reference)| *reference == whole)
            && types.replace_members(child, &[(child, whole)], true) == body
        {
            return child;
        }
        self.reopened.insert(key, whole);
        whole
    }
}

#[cfg(test)]
#[path = "clash_test.rs"]
mod clash_test;
