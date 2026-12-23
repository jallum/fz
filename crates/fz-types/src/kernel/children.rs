//! The one traversal of a descriptor's child types.
//!
//! A descriptor names its children on five axes: tuple fields, list elements,
//! resource payloads, record values, and an arrow's arguments, result and
//! closure captures. Every walk over interned types asks this module for them,
//! so no walker restates which positions a descriptor has.

use super::conj::{Conj, Signs};
use super::descr::Descr;
use super::sigs::{ArrowSig, ConsSig};
use super::{CallableValueKind, MapKey, Ty, Types, is_struct_module_key};
use crate::types::ClosureTarget;

/// What a child type is to the descriptor that names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ChildRole {
    /// A value the descriptor holds: a tuple field, list element, resource
    /// payload or record value.
    Value,
    /// The record value under the struct-module key: a module name, not data.
    StructModule,
    /// An argument or result of an ordinary arrow: the surface of a callable.
    Surface,
    /// An argument or result of a closure literal's arrow. Its variables belong
    /// to the closure.
    LiteralSurface,
    /// A value a closure literal captured, with the closure that holds it.
    Capture {
        kind: CallableValueKind,
        fn_id: Option<ClosureTarget>,
    },
}

impl Descr {
    /// Every child type, each with its role.
    pub(super) fn children(&self) -> impl Iterator<Item = (Ty, ChildRole)> + '_ {
        let tuples = self
            .tuples
            .iter()
            .flat_map(|c| c.sigs())
            .flat_map(|sig| sig.elems.iter().map(|ty| (*ty, ChildRole::Value)));
        let lists = self
            .lists
            .iter()
            .flat_map(|c| c.sigs())
            .filter_map(|sig| sig.cons)
            .flat_map(|cons| {
                // A first cell that ranges over every cell is the cells' own
                // child, not a second one.
                let head = (cons.head != cons.elem).then_some((cons.head, ChildRole::Value));
                head.into_iter()
                    .chain([(cons.elem, ChildRole::Value), (cons.last, ChildRole::Value)])
                    .chain(cons.tail.map(|t| (t, ChildRole::Value)))
            });
        let resources = self
            .resources
            .iter()
            .flat_map(|c| c.sigs())
            .map(|sig| (sig.payload, ChildRole::Value));
        let maps = self.maps.iter().flat_map(|c| c.sigs()).flat_map(|sig| {
            let fields = sig.fields.iter().map(|(key, field)| (field.ty, field_role(key)));
            let domains = sig.domains.tys().map(|ty| (ty, ChildRole::Value));
            fields.chain(domains)
        });
        let funcs = self.funcs.iter().flat_map(|c| c.sigs()).flat_map(|sig| {
            let surface = surface_role(sig);
            let captures = sig.lit.iter().flat_map(|lit| {
                lit.captures.iter().map(move |ty| {
                    (
                        *ty,
                        ChildRole::Capture {
                            kind: lit.kind,
                            fn_id: lit.fn_id,
                        },
                    )
                })
            });
            sig.args
                .iter()
                .chain(std::iter::once(&sig.ret))
                .map(move |ty| (*ty, surface))
                .chain(captures)
        });
        tuples.chain(lists).chain(resources).chain(maps).chain(funcs)
    }

    /// Give every child type the id `renaming` gives it, in place.
    ///
    /// A renaming picks an id: it cannot build a type, so it cannot answer
    /// with one made for the purpose. The id it picks is to hold what the id
    /// it was asked about held, and then a cell's cells and ending, renamed
    /// like any child, still follow from its renamed head and tail. A map
    /// that changes what a child holds is [`Types::map_children`].
    ///
    /// Known fault: one caller is not a renaming. The recursive solver's
    /// equation graph (`equation_graph` in `recursive.rs`) names a child that
    /// mentions a binder by the node of its equation, and a binder holds
    /// nothing where its equation holds values. A cell whose tail names a
    /// binder stores the cells and ending it had over the empty binder;
    /// `unfold_folded` reads them again through the equations for a clause
    /// that is one plain signature, and leaves a clause that intersects or
    /// subtracts as it was. With `X = int | [:a | Y]` and
    /// `Y = int | ([:b | X] - [:b | int])`, `Y` holds `[:b, :a | int]` and
    /// `list_element_type(Y)` is `:b`.
    pub(super) fn rename_children(&mut self, renaming: &impl Fn(Ty) -> Ty) {
        self.map_children_by(Signs::All, &mut Rename(renaming));
    }

    /// Drop every subtracted signature that `other` does not subtract in the
    /// same clause. `other` has this descriptor's clauses, one for one.
    pub(super) fn keep_negatives_shared_with(&mut self, other: &Descr) {
        keep_shared_negatives(&mut self.tuples, &other.tuples);
        keep_shared_negatives(&mut self.lists, &other.lists);
        keep_shared_negatives(&mut self.resources, &other.resources);
        keep_shared_negatives(&mut self.maps, &other.maps);
        keep_shared_negatives(&mut self.funcs, &other.funcs);
    }

    fn map_children_by(&mut self, signs: Signs, map: &mut impl ChildMap) {
        for sig in self.tuples.iter_mut().flat_map(|c| c.sigs_mut_of(signs)) {
            sig.elems
                .iter_mut()
                .for_each(|ty| *ty = map.child(*ty, ChildRole::Value));
        }
        for cons in self
            .lists
            .iter_mut()
            .flat_map(|c| c.sigs_mut_of(signs))
            .filter_map(|sig| sig.cons.as_mut())
        {
            *cons = match cons.tail {
                Some(tail) => {
                    let head = map.child(cons.head, ChildRole::Value);
                    let tail = map.child(tail, ChildRole::Value);
                    map.cell(*cons, head, tail)
                }
                None => summary_mapped(*cons, &mut |ty| map.child(ty, ChildRole::Value)),
            };
        }
        for sig in self.resources.iter_mut().flat_map(|c| c.sigs_mut_of(signs)) {
            sig.payload = map.child(sig.payload, ChildRole::Value);
        }
        for sig in self.maps.iter_mut().flat_map(|c| c.sigs_mut_of(signs)) {
            for (key, field) in sig.fields.iter_mut() {
                field.ty = map.child(field.ty, field_role(key));
            }
            for ty in sig.domains.tys_mut() {
                *ty = map.child(*ty, ChildRole::Value);
            }
        }
        for sig in self.funcs.iter_mut().flat_map(|c| c.sigs_mut_of(signs)) {
            let surface = surface_role(sig);
            sig.args.iter_mut().for_each(|ty| *ty = map.child(*ty, surface));
            sig.ret = map.child(sig.ret, surface);
            if let Some(lit) = &mut sig.lit {
                let role = ChildRole::Capture {
                    kind: lit.kind,
                    fn_id: lit.fn_id,
                };
                lit.captures.iter_mut().for_each(|ty| *ty = map.child(*ty, role));
            }
        }
    }
}

/// A list that states no tail, with its first cell, cells and ending mapped.
/// A first cell that ranges over every cell is the cells' own child, and is
/// mapped as them.
fn summary_mapped(list: ConsSig, f: &mut impl FnMut(Ty) -> Ty) -> ConsSig {
    let ranges_over_cells = list.head == list.elem;
    let narrower_head = (!ranges_over_cells).then(|| f(list.head));
    let elem = f(list.elem);
    ConsSig {
        tail: None,
        head: narrower_head.unwrap_or(elem),
        elem,
        last: f(list.last),
    }
}

/// What a walk makes of a descriptor's children.
trait ChildMap {
    fn child(&mut self, ty: Ty, role: ChildRole) -> Ty;

    /// The cell `was` over its mapped head and tail.
    fn cell(&mut self, was: ConsSig, head: Ty, tail: Ty) -> ConsSig;
}

/// A map that gives each child another id for what it holds.
struct Rename<'f, F>(&'f F);

impl<F: Fn(Ty) -> Ty> ChildMap for Rename<'_, F> {
    fn child(&mut self, ty: Ty, _: ChildRole) -> Ty {
        (self.0)(ty)
    }

    fn cell(&mut self, was: ConsSig, head: Ty, tail: Ty) -> ConsSig {
        ConsSig {
            tail: Some(tail),
            head,
            elem: (self.0)(was.elem),
            last: (self.0)(was.last),
        }
    }
}

/// A map that may change what a child holds.
struct Change<'t, F> {
    types: &'t mut Types,
    f: F,
}

impl<F: FnMut(&mut Types, Ty, ChildRole) -> Ty> ChildMap for Change<'_, F> {
    fn child(&mut self, ty: Ty, role: ChildRole) -> Ty {
        (self.f)(self.types, ty, role)
    }

    /// A cell's cells and ending are what its head and tail make them, so a
    /// cell over another head or tail is built over the two.
    fn cell(&mut self, was: ConsSig, head: Ty, tail: Ty) -> ConsSig {
        if head == was.head && Some(tail) == was.tail {
            return was;
        }
        self.types.cell_sig(head, tail)
    }
}

impl Types {
    /// `d` with every child type replaced by what `f` makes of it, where `f`
    /// may answer with a type that holds something else. A cell is asked
    /// about its head and its tail alone.
    pub(super) fn map_children(&mut self, mut d: Descr, f: &mut impl FnMut(&mut Types, Ty, ChildRole) -> Ty) -> Descr {
        d.map_children_by(Signs::All, &mut Change { types: self, f });
        d
    }

    /// [`Self::map_children`] over the positive signatures alone: what a
    /// clause subtracts is left exactly as it is.
    pub(super) fn map_positive_children(
        &mut self,
        mut d: Descr,
        f: &mut impl FnMut(&mut Types, Ty, ChildRole) -> Ty,
    ) -> Descr {
        d.map_children_by(Signs::Positive, &mut Change { types: self, f });
        d
    }
}

fn keep_shared_negatives<T: PartialEq>(clauses: &mut [Conj<T>], others: &[Conj<T>]) {
    assert_eq!(clauses.len(), others.len(), "the two descriptors have the same clauses");
    for (clause, other) in clauses.iter_mut().zip(others) {
        clause.neg.retain(|sig| other.neg.contains(sig));
    }
}

fn field_role(key: &MapKey) -> ChildRole {
    if is_struct_module_key(key) {
        ChildRole::StructModule
    } else {
        ChildRole::Value
    }
}

fn surface_role(sig: &ArrowSig) -> ChildRole {
    if sig.lit.is_some() {
        ChildRole::LiteralSurface
    } else {
        ChildRole::Surface
    }
}
