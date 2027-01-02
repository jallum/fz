//! Capped counts of distinct finite values.

use crate::fast_hash::HashMap;

use super::TyCtx;
use super::attrs::{runtime_axes_are_value_sets, runtime_children_are_value_sets};
use super::bits::BasicBits;
use super::descr::Descr;
use super::emptiness::clause_holds_empty;
use super::sigs::{ListSig, MapSig, TupleSig};

/// The exact count, saturated at `cap`, when the runtime domains used by the
/// proof are understood. An unresolved domain may still have any capacity.
pub(super) fn capacity(cx: TyCtx<'_>, domain: &Descr, cap: usize) -> Option<usize> {
    if cap == 0 {
        return Some(0);
    }
    let mut counter = Counter {
        cx,
        cap,
        domains: HashMap::default(),
        equations: Vec::new(),
    };
    let root = counter.equation(domain);
    counter.solve(root)
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Bounds {
    low: usize,
    high: usize,
}

impl Bounds {
    fn exact(count: usize) -> Self {
        Self {
            low: count,
            high: count,
        }
    }

    fn unknown(cap: usize) -> Self {
        Self { low: 0, high: cap }
    }

    fn add(self, other: Self, cap: usize) -> Self {
        Self {
            low: self.low.saturating_add(other.low).min(cap),
            high: self.high.saturating_add(other.high).min(cap),
        }
    }

    fn multiply(self, other: Self, cap: usize) -> Self {
        Self {
            low: self.low.saturating_mul(other.low).min(cap),
            high: self.high.saturating_mul(other.high).min(cap),
        }
    }
}

#[derive(Default)]
struct Equation {
    leaves: Bounds,
    products: Vec<Vec<Factor>>,
}

struct Factor {
    domain: usize,
    optional: bool,
}

struct Counter<'a> {
    cx: TyCtx<'a>,
    cap: usize,
    domains: HashMap<Descr, usize>,
    equations: Vec<Equation>,
}

impl Counter<'_> {
    fn equation(&mut self, domain: &Descr) -> usize {
        if let Some(&id) = self.domains.get(domain) {
            return id;
        }
        let id = self.equations.len();
        // Coordinate splits recombine the existing signatures in the input
        // and arena, deduplicating literals and clauses. This leaves finitely
        // many descriptor spellings, including across recursive coordinates.
        self.domains.insert(domain.clone(), id);
        self.equations.push(Equation::default());
        self.equations[id] = self.build(domain);
        id
    }

    fn build(&mut self, domain: &Descr) -> Equation {
        let mut equation = Equation::default();
        if domain.looks_empty() {
            return equation;
        }
        if !domain.brands.is_any() {
            equation.leaves = Bounds::unknown(self.cap);
            return equation;
        }
        let empty_list = domain.lists.iter().any(clause_holds_empty);
        // An atom table uses u32 ids. A cofinite set supplies any small cap
        // after accounting for the names excluded from that table.
        let atoms = domain.atoms.finite_len().map_or_else(
            || Bounds {
                low: (u32::MAX as usize)
                    .saturating_sub(domain.atoms.values.len())
                    .min(self.cap),
                high: self.cap,
            },
            |count| Bounds::exact(count.min(self.cap)),
        );
        equation.leaves = atoms.add(Bounds::exact(usize::from(empty_list)), self.cap);
        // The integer lane represents every i64. Even on a 64-bit host its
        // cardinality exceeds any representable cap.
        // An open-arity clause admits every tuple at an arity beyond its
        // finite set of cuts, including a full integer coordinate.
        if domain.basic.contains_all(BasicBits::INT) || domain.tuples.iter().any(|clause| clause.pos.is_empty()) {
            equation.leaves = Bounds::exact(self.cap);
        }
        if equation.leaves.low == self.cap {
            return equation;
        }
        let has_nonempty_lists = domain
            .lists
            .iter()
            .any(|clause| clause.pos.iter().all(|sig| sig.cons.is_some()));
        if !domain.basic.is_empty()
            || !domain.opaques.is_none()
            || !domain.vars.is_none()
            || !domain.resources.is_empty()
            || !domain.funcs.is_empty()
        {
            equation.leaves.high = self.cap;
        }
        match tuple_rectangles(self.cx, domain) {
            Some(rectangles) => {
                equation.products = rectangles
                    .into_iter()
                    .map(|fields| fields.iter().map(|field| self.factor(field, false)).collect())
                    .collect();
            }
            None => equation.leaves.high = self.cap,
        }
        if has_nonempty_lists {
            if let Some((head, tail)) = exact_cell(self.cx, domain) {
                let head = self.factor(head, false);
                let tail = self.factor(tail, false);
                equation.products.push(vec![head, tail]);
            } else {
                equation.leaves.high = self.cap;
            }
        }
        if !domain.maps.is_empty() {
            if let Some(map) = closed_map(self.cx, domain) {
                let fields = map
                    .fields
                    .values()
                    .map(|field| self.factor(self.cx.descr(&field.ty), field.optional))
                    .collect();
                equation.products.push(fields);
            } else {
                equation.leaves.high = self.cap;
            }
        }
        equation
    }

    fn factor(&mut self, domain: &Descr, optional: bool) -> Factor {
        Factor {
            domain: self.equation(domain),
            optional,
        }
    }

    fn solve(&self, root: usize) -> Option<usize> {
        // Each positive equation is a sum of disjoint alternatives. Every
        // product adds one structural node. Starting at zero therefore counts only
        // values of finite depth. A changing bound increases by at least one
        // and can never exceed the cap, including across back edges.
        let mut counts = vec![Bounds::default(); self.equations.len()];
        loop {
            let mut changed = false;
            for (id, equation) in self.equations.iter().enumerate().rev() {
                let count = equation.products.iter().fold(equation.leaves, |sum, product| {
                    let count = product.iter().fold(Bounds::exact(1), |count, field| {
                        let absent = Bounds::exact(usize::from(field.optional));
                        count.multiply(counts[field.domain].add(absent, self.cap), self.cap)
                    });
                    sum.add(count, self.cap)
                });
                changed |= count != counts[id];
                counts[id] = count;
            }
            let count = counts[root];
            if count.low == self.cap || !changed {
                return (count.low == count.high).then_some(count.low);
            }
        }
    }
}

// A constructed cell contributes exactly its head/tail product. The
// homogeneous list signature without an exact tail admits varying lengths.
fn exact_cell<'a>(cx: TyCtx<'a>, domain: &Descr) -> Option<(&'a Descr, &'a Descr)> {
    let [clause] = domain.lists.as_slice() else {
        return None;
    };
    let [ListSig { cons: Some(cell), .. }] = clause.pos.as_slice() else {
        return None;
    };
    if !clause.neg.is_empty() {
        return None;
    }
    Some((cx.descr(&cell.head()), cx.descr(&cell.tail()?)))
}

// Strict map term identity is determined by the key set and the value at each
// key. With the unnamed domains closed, named atom and integer keys are all
// distinct and independent. An optional key adds one choice for absence.
fn closed_map<'a>(cx: TyCtx<'_>, domain: &'a Descr) -> Option<&'a MapSig> {
    let [clause] = domain.maps.as_slice() else {
        return None;
    };
    let [map] = clause.pos.as_slice() else {
        return None;
    };
    (clause.neg.is_empty() && map.domains.tys().all(|ty| cx.descr(&ty).looks_empty())).then_some(map)
}

type Rectangle = Vec<Descr>;
type Row<'a> = Vec<(&'a TupleSig, bool)>;

fn tuple_rectangles(cx: TyCtx<'_>, domain: &Descr) -> Option<Vec<Rectangle>> {
    if let [clause] = domain.tuples.as_slice()
        && clause.neg.is_empty()
        && let [sig] = clause.pos.as_slice()
    {
        return Some(vec![signature_rectangle(cx, sig)?]);
    }

    let mut by_arity = std::collections::BTreeMap::<usize, Vec<Row<'_>>>::new();
    for clause in &domain.tuples {
        let first = clause.pos.first().expect("open arity saturates the count");
        let arity = first.elems.len();
        if clause.pos.iter().any(|sig| sig.elems.len() != arity) {
            continue;
        }
        let keep = clause.pos.iter().map(|sig| (sig, true));
        let cut = clause
            .neg
            .iter()
            .filter(|sig| sig.elems.len() == arity)
            .map(|sig| (sig, false));
        let row: Row<'_> = keep.chain(cut).collect();
        if row
            .iter()
            .any(|(sig, _)| !sig.equal.is_empty() || sig.elems.iter().any(|ty| !can_split(cx, cx.descr(ty))))
        {
            return None;
        }
        by_arity.entry(arity).or_default().push(row);
    }
    let mut rectangles = Vec::new();
    for (arity, rows) in by_arity {
        partition(cx, vec![Descr::any(); arity], &rows, &mut rectangles)?;
    }
    Some(rectangles)
}

/// A single positive signature has one independent coordinate per equality
/// class. Identical class members contribute one domain, however many fields
/// repeat their value in the resulting tuple.
fn signature_rectangle(cx: TyCtx<'_>, sig: &TupleSig) -> Option<Rectangle> {
    let mut fields: Vec<_> = sig.elems.iter().map(|ty| Some(cx.descr(ty).clone())).collect();
    for &(anchor, repeated) in &sig.equal {
        let field = fields[repeated].take().expect("each repeated field has one anchor");
        let first = fields[anchor].as_mut().expect("an anchor is not a repeated field");
        if *first == field || field.looks_full() {
            continue;
        }
        if first.looks_full() {
            *first = field;
        } else if can_split(cx, first) && can_split(cx, &field) {
            *first = first.intersect(&field);
        } else {
            return None;
        }
    }
    Some(fields.into_iter().flatten().collect())
}

fn partition(cx: TyCtx<'_>, fields: Rectangle, rows: &[Row<'_>], rectangles: &mut Vec<Rectangle>) -> Option<()> {
    let Some(first) = rows.first() else {
        return Some(());
    };
    let Some(&(sig, _)) = first.first() else {
        rectangles.push(fields);
        return Some(());
    };
    // The yes and no branches assign one signature's truth for the whole
    // rectangle. A first-missed-field split makes the no rectangles disjoint
    // even when several fields miss. Every branch removes that signature.
    let select = |matched: bool| -> Vec<Row<'_>> {
        rows.iter()
            .filter(|row| !row.contains(&(sig, !matched)))
            .map(|row| row.iter().copied().filter(|(other, _)| *other != sig).collect())
            .collect()
    };
    let yes = select(true);
    let no = select(false);
    let mut met = Vec::with_capacity(fields.len());
    for (i, (field, ty)) in fields.iter().zip(&sig.elems).enumerate() {
        let required = cx.descr(ty);
        let identity = field == required || required.looks_full();
        let unrestricted = field.looks_full();
        if !no.is_empty() && !identity {
            let cut = field.diff(required);
            if !cut.looks_empty() {
                let miss = met
                    .iter()
                    .cloned()
                    .chain([cut])
                    .chain(fields[i + 1..].iter().cloned())
                    .collect();
                partition(cx, miss, &no, rectangles)?;
            }
        }
        let meet = if unrestricted {
            required.clone()
        } else if identity {
            field.clone()
        } else {
            field.intersect(required)
        };
        if meet.looks_empty() {
            return Some(());
        }
        met.push(meet);
    }
    partition(cx, met, &yes, rectangles)
}

// Brand rectangles can widen on subtraction. Unresolved nominal kinds can
// share runtime values with the known structural kinds.
fn can_split(cx: TyCtx<'_>, domain: &Descr) -> bool {
    domain.looks_full()
        || domain.looks_empty()
        || domain.brands.is_any() && runtime_axes_are_value_sets(domain) && runtime_children_are_value_sets(cx, domain)
}

#[cfg(test)]
#[path = "capacity_test.rs"]
mod capacity_test;
