//! The context-free facts about a type, computed once when it is interned.
//!
//! A [`Ty`] never changes meaning, so a fact that follows from the children's
//! facts and the descriptor alone is settled the moment the descriptor is
//! stored. The children of an ordinary type are interned before it; the
//! members of a recursive type name each other, and their facts are the least
//! fixpoint of the same rule over the cluster. Walkers read it through
//! [`TyCtx`](super::TyCtx) in one read where a recursion would revisit
//! every shared child once per parent.
//!
//! An attribute is a function of the descriptor and its children's attributes
//! only. Nothing mutable, such as which closures the world has registered, may
//! feed one: it would go stale where the descriptor does not.

use crate::fast_hash::HashSet;

use super::children::ChildRole;
use super::descr::Descr;
use super::{Ty, TyCtx};

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct TyAttrs(u16);

/// A type variable occurs somewhere, a closure literal's own arrow included.
const HAS_VARS: u16 = 1;
/// A type variable that evidence still has to solve occurs somewhere: every
/// variable except those in a closure literal's own arrow.
const HAS_OPEN_VARS: u16 = 2;
/// A closure literal occurs somewhere.
const MENTIONS_CLOSURE_LITERAL: u16 = 4;
/// A list, callable or variable occurs somewhere: the leaves a structural
/// address can be minted at.
const HAS_ADDRESS_LEAF: u16 = 8;
/// A finite atom set that is neither empty nor all atoms occurs somewhere a
/// value can sit.
const NAMES_A_LITERAL: u16 = 16;
/// A member of a recursive type occurs somewhere, the type itself included.
const RECURSIVE: u16 = 32;
/// The type is a node of a recursive equation still being solved: its
/// descriptor is in the arena so emptiness can walk it, but nothing has
/// proved it inhabited yet.
const UNSETTLED: u16 = 64;
/// A constructed list cell retains its tail at this node or below it.
const HAS_EXACT_TAIL: u16 = 128;
/// A tuple signature links sibling fields at this node or below it.
const HAS_TUPLE_EQUALITY: u16 = 256;
/// A runtime equality proof must account for nominal evidence or callables.
const HAS_RUNTIME_METADATA: u16 = 512;
/// Every list branch ends at an explicit empty tail.
const FINITE_SPINE: u16 = 1024;
/// The positive clauses bound the lengths even when a signed clause excludes values.
const BOUNDED_SPINE: u16 = 8192;
/// The finite spine has only one length and one sequence of cells.
const SINGLE_SPINE: u16 = 2048;
/// A callable clause has a signature here or in a child position.
const HAS_ARROW_SIGNATURE: u16 = 4096;
/// A value position holds a positional tail or a head distinct from its cells.
const HAS_FORGETTABLE_LIST_HEAD: u16 = 1 << 14;

impl TyAttrs {
    pub(super) fn has_forgettable_list_head(self) -> bool {
        self.0 & HAS_FORGETTABLE_LIST_HEAD != 0
    }

    pub(super) fn has_arrow_signature(self) -> bool {
        self.0 & HAS_ARROW_SIGNATURE != 0
    }
    pub(super) fn has_bounded_spine(self) -> bool {
        self.0 & BOUNDED_SPINE != 0
    }

    pub(super) fn has_finite_spine(self) -> bool {
        self.0 & FINITE_SPINE != 0
    }

    pub(super) fn has_single_spine(self) -> bool {
        self.0 & SINGLE_SPINE != 0
    }

    pub(super) fn has_exact_tail(self) -> bool {
        self.0 & HAS_EXACT_TAIL != 0
    }

    pub(super) fn has_tuple_equality(self) -> bool {
        self.0 & HAS_TUPLE_EQUALITY != 0
    }

    pub(super) fn has_runtime_metadata(self) -> bool {
        self.0 & HAS_RUNTIME_METADATA != 0
    }

    /// Whether any type variable occurs at any depth.
    pub(super) fn has_vars(self) -> bool {
        self.0 & HAS_VARS != 0
    }

    /// Whether a type variable evidence still has to solve occurs at any depth.
    /// A closure literal's own arrow binds its variables; its captures do not.
    pub(super) fn has_open_vars(self) -> bool {
        self.0 & HAS_OPEN_VARS != 0
    }

    /// Whether a closure literal occurs at any depth.
    pub(super) fn mentions_closure_literal(self) -> bool {
        self.0 & MENTIONS_CLOSURE_LITERAL != 0
    }

    /// Whether the type has no list, callable or variable at any depth, so no
    /// structural address is ever minted below it.
    pub(super) fn path_free(self) -> bool {
        self.0 & HAS_ADDRESS_LEAF == 0
    }

    /// Whether no specific atom occurs at any depth a value can sit in. A
    /// callable's arguments and result are its surface, not a value.
    pub(super) fn literal_blind(self) -> bool {
        self.0 & NAMES_A_LITERAL == 0
    }

    /// Whether a member of a recursive type occurs at any depth, so a walk
    /// below this type can arrive where it started.
    pub(super) fn recursive(self) -> bool {
        self.0 & RECURSIVE != 0
    }

    /// Whether this is a node of a recursive equation still being solved.
    pub(super) fn unsettled(self) -> bool {
        self.0 & UNSETTLED != 0
    }

    /// The attributes of a member of a recursive type, or of a node of one
    /// still being solved.
    pub(super) fn with_recursion(self, unsettled: bool) -> Self {
        let bits = if unsettled { RECURSIVE | UNSETTLED } else { RECURSIVE };
        TyAttrs(self.0 | bits)
    }
}

/// The attributes of a descriptor whose children are all interned, `attrs`
/// indexed by their handles.
pub(super) fn attrs_of(attrs: &[TyAttrs], d: &Descr) -> TyAttrs {
    attrs_from(d, |child| attrs[child.0 as usize])
}

/// The attributes of a descriptor, its children's attributes read through
/// `child_attrs`. A recursive type's members name each other, so their
/// attributes are a fixpoint the caller iterates through this function.
pub(super) fn attrs_from(d: &Descr, child_attrs: impl Fn(Ty) -> TyAttrs) -> TyAttrs {
    let mut bits = spine_bits(d, &child_attrs);
    if d.funcs.iter().any(|c| !c.is_top()) {
        bits |= HAS_ARROW_SIGNATURE;
    }
    if d.lists.iter().any(|clause| clause.has_exact_tail()) {
        bits |= HAS_EXACT_TAIL;
    }
    if d.lists.iter().flat_map(|clause| &clause.pos).any(|sig| {
        sig.cons
            .is_some_and(|cons| cons.tail().is_some() || cons.head() != cons.elem())
    }) {
        bits |= HAS_FORGETTABLE_LIST_HEAD;
    }
    if d.tuples.iter().any(super::tuple_clause_has_equality) {
        bits |= HAS_TUPLE_EQUALITY;
    }
    if !d.vars.values.is_empty() {
        bits |= HAS_VARS | HAS_OPEN_VARS;
    }
    if !d.vars.is_none() || !d.lists.is_empty() || !d.funcs.is_empty() {
        bits |= HAS_ADDRESS_LEAF;
    }
    let empty = d.looks_empty();
    let compare_runtime = !empty && !d.looks_full();
    if compare_runtime && (!d.brands.is_any() || !runtime_axes_are_value_sets(d)) {
        bits |= HAS_RUNTIME_METADATA;
    }
    if !empty && !d.atoms.is_none() && !d.atoms.is_any() {
        bits |= NAMES_A_LITERAL;
    }
    for (child, role) in d.children() {
        let child = child_attrs(child).0;
        bits |= child
            & (HAS_VARS
                | MENTIONS_CLOSURE_LITERAL
                | HAS_ARROW_SIGNATURE
                | HAS_ADDRESS_LEAF
                | RECURSIVE
                | HAS_EXACT_TAIL
                | HAS_TUPLE_EQUALITY);
        if compare_runtime {
            bits |= child & HAS_RUNTIME_METADATA;
        }
        if role == ChildRole::Value {
            bits |= child & HAS_FORGETTABLE_LIST_HEAD;
        }
        if role != ChildRole::LiteralSurface {
            bits |= child & HAS_OPEN_VARS;
        }
        if role == ChildRole::LiteralSurface {
            bits |= MENTIONS_CLOSURE_LITERAL;
        }
        let holds_a_value = matches!(
            role,
            ChildRole::Value | ChildRole::StructModule | ChildRole::Capture { .. }
        );
        if holds_a_value && !empty {
            bits |= child & NAMES_A_LITERAL;
        }
    }
    TyAttrs(bits)
}

fn spine_bits(d: &Descr, child_attrs: impl Fn(Ty) -> TyAttrs) -> u16 {
    if d.lists.is_empty() || !d.is_pure_list_family() {
        return 0;
    }
    let mut bits = if d.lists.len() == 1 {
        SINGLE_SPINE | FINITE_SPINE | BOUNDED_SPINE
    } else {
        FINITE_SPINE | BOUNDED_SPINE
    };
    for clause in &d.lists {
        let [sig] = clause.pos.as_slice() else {
            return 0;
        };
        if !clause.neg.is_empty() {
            bits &= BOUNDED_SPINE;
        }
        if let Some(cons) = sig.cons {
            let Some(tail) = cons.tail() else { return 0 };
            bits &= child_attrs(tail).0;
            if sig.empty {
                bits &= FINITE_SPINE | BOUNDED_SPINE;
            }
        } else if !sig.empty {
            return 0;
        }
    }
    bits
}

/// At this depth, opaque tags and type variables can alias other kinds, while
/// callable surfaces carry evidence that strict closure equality never reads.
pub(super) fn runtime_axes_are_value_sets(d: &Descr) -> bool {
    d.opaques.is_none() && d.vars.is_none() && d.funcs.is_empty()
}

/// Whether typed set operations on these children can decide runtime value
/// distinctions. During recursive construction, a cluster can be queried
/// before its context-free attributes have reached their fixed point.
pub(super) fn runtime_children_are_value_sets(cx: TyCtx<'_>, d: &Descr) -> bool {
    fn pending(cx: TyCtx<'_>, ty: &Ty) -> bool {
        let attr = cx.attrs(ty);
        attr.unsettled() || (attr.recursive() && !cx.recursion.committing.is_empty())
    }

    let mut unsettled = Vec::new();
    for (child, _) in d.children() {
        if pending(cx, &child) {
            unsettled.push(child);
        } else if cx.attrs(&child).has_runtime_metadata() {
            return false;
        }
    }
    let mut seen = HashSet::default();
    while let Some(ty) = unsettled.pop() {
        if !seen.insert(ty) {
            continue;
        }
        let child = cx.descr(&ty);
        if child.looks_empty() || child.looks_full() {
            continue;
        }
        if !child.brands.is_any() || !runtime_axes_are_value_sets(child) {
            return false;
        }
        for (nested, _) in child.children() {
            if pending(cx, &nested) {
                unsettled.push(nested);
            } else if cx.attrs(&nested).has_runtime_metadata() {
                return false;
            }
        }
    }
    true
}
