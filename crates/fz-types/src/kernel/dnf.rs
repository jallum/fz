//! DNF operations: union, intersection and negation.
//!
//! Nothing here knows what an axis MEANS. A union concatenates clauses, an
//! intersection takes their product, a negation distributes -- the rewrites
//! that read a denotation live in `types::axis` and run where identity is
//! assigned.

use super::conj::Conj;

pub(crate) fn dnf_union<T: Clone + PartialEq>(a: &[Conj<T>], b: &[Conj<T>]) -> Vec<Conj<T>> {
    // ∨ is idempotent. Dedup exact-duplicate clauses at
    // union to keep the DNF in a canonical-enough form for diagnostic
    // output and downstream consumers. Without this, repeated unions
    // of equal Descrs pile up clauses (`/tmp/sum.fz` showed 15 copies
    // of `list(1|2|3|4|5)` from recursive narrowing).
    //
    // Soundness: `A ∨ A = A` is unconditionally true. We compare
    // clauses via derived PartialEq (structural equality through
    // `Conj.pos / .neg`).
    //
    // We do NOT merge same-shape clauses (`list(A) ∨ list(B) →
    // list(A∨B)`) — that's unsound for heterogeneous lists
    // (`[1, 2.0]` lives in `list(int∨float)` but not `list(int) ∨
    // list(float)`). Absorbing a clause its siblings already cover is
    // semantic, so it lives above the descriptor kernel, in `types::axis`.
    let mut out: Vec<Conj<T>> = Vec::with_capacity(a.len() + b.len());
    for c in a {
        if !out.contains(c) {
            out.push(c.clone());
        }
    }
    for c in b {
        if !out.contains(c) {
            out.push(c.clone());
        }
    }
    out
}

/// Whether every clause of `a ∧ b` satisfies `holds`. Each pair of clauses is
/// met and judged on its own, so the product is never kept, and the walk stops
/// at the first pair that fails.
pub(crate) fn every_meet<T: Clone + PartialEq>(
    a: &[Conj<T>],
    b: &[Conj<T>],
    mut holds: impl FnMut(&Conj<T>) -> bool,
) -> bool {
    a.iter().all(|left| {
        b.iter().all(|right| {
            let met = Conj {
                pos: merge_factors(&left.pos, &right.pos, FactorSource::Raw),
                neg: merge_factors(&left.neg, &right.neg, FactorSource::Raw),
            };
            met.pos.iter().any(|p| met.neg.contains(p)) || holds(&met)
        })
    })
}

pub(crate) fn dnf_intersect<T: Clone + PartialEq>(a: &[Conj<T>], b: &[Conj<T>]) -> Vec<Conj<T>> {
    intersect_clauses(a, b, FactorSource::Raw)
}

#[derive(Clone, Copy)]
enum FactorSource {
    Raw,
    Complement,
}

fn intersect_clauses<T: Clone + PartialEq>(a: &[Conj<T>], b: &[Conj<T>], source: FactorSource) -> Vec<Conj<T>> {
    dnf_intersect_with(a, b, |left, right| {
        Some(Conj {
            pos: merge_factors(&left.pos, &right.pos, source),
            neg: merge_factors(&left.neg, &right.neg, source),
        })
    })
}

/// The one clause-product skeleton behind both intersections: the structural
/// kernel (`Descr::intersect`, via [`dnf_intersect`]) concatenates clause
/// literals, while the semantic path (`Types::intersect`) collapses same-shape
/// positives through `MergeSig` and reports provably-empty merges as `None`.
///
/// The product is kept hygienic as it is built:
/// merges that prove the clause empty are skipped (`merge` returns `None`),
/// clauses containing a literal both positively and negatively are empty
/// (`P ∧ ¬P = ∅`, sound structurally without any semantic query), and
/// a clause another kept clause covers is dropped (`A ∨ (A ∧ B) = A`, which
/// subsumes the duplicate, `A ∨ A = A`, that `dnf_union` also collapses).
/// Without this, iterated intersections snowball, and one `dnf_neg` over
/// the result distributes into millions of clauses (00277 built 2^21): the
/// negation of n clauses sharing one negative is two clauses, not 2^n.
pub(crate) fn dnf_intersect_with<T: Clone + PartialEq>(
    a: &[Conj<T>],
    b: &[Conj<T>],
    mut merge: impl FnMut(&Conj<T>, &Conj<T>) -> Option<Conj<T>>,
) -> Vec<Conj<T>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(a.len().max(b.len()));
    for c1 in a {
        for c2 in b {
            let Some(merged) = merge(c1, c2) else {
                continue;
            };
            if merged.pos.iter().any(|p| merged.neg.contains(p)) {
                continue;
            }
            if out.iter().any(|kept| covers(kept, &merged)) {
                continue;
            }
            out.retain(|kept| !covers(&merged, kept));
            out.push(merged);
        }
    }
    out
}

/// Whether `wider` holds everything `narrower` does: every literal `wider` asks
/// of a value, `narrower` asks too, so `narrower` can only be the smaller set.
/// Equal clauses cover each other.
fn covers<T: PartialEq>(wider: &Conj<T>, narrower: &Conj<T>) -> bool {
    wider.pos.iter().all(|p| narrower.pos.contains(p)) && wider.neg.iter().all(|n| narrower.neg.contains(n))
}

/// ¬(⋁ Cᵢ) = ⋀ ¬Cᵢ. Each ¬Cᵢ is a DNF (disjunction of single-literal
/// clauses); we intersect them all together. Duplicate clauses contribute
/// duplicate factors (`¬A ∧ ¬A = ¬A`) and are skipped — the product is
/// exponential in the factor count, so idempotence is applied to the input,
/// not just the output.
pub(crate) fn dnf_neg<T: Clone + PartialEq>(d: &[Conj<T>]) -> Vec<Conj<T>> {
    let mut acc: Vec<Conj<T>> = vec![Conj::top()]; // start with "true"
    let mut seen: Vec<&Conj<T>> = Vec::with_capacity(d.len());
    for c in d {
        if seen.contains(&c) {
            continue;
        }
        seen.push(c);
        let neg_c = neg_clause(c);
        acc = dnf_intersect(&acc, &neg_c);
    }
    acc
}

/// `a ∧ ¬b`. An empty `a` has nothing to subtract from, so `b` is not negated
/// for it.
pub(crate) fn dnf_diff<T: Clone + PartialEq>(a: &[Conj<T>], b: &[Conj<T>]) -> Vec<Conj<T>> {
    if a.is_empty() {
        return Vec::new();
    }
    intersect_clauses(a, &dnf_neg(b), FactorSource::Complement)
}

fn merge_factors<T: Clone + PartialEq>(left: &[T], right: &[T], source: FactorSource) -> Vec<T> {
    // Negation already removed repeats within its factors.
    if left.is_empty() && matches!(source, FactorSource::Complement) {
        return right.to_vec();
    }
    let mut merged = left.to_vec();
    for factor in right {
        if !merged.contains(factor) {
            merged.push(factor.clone());
        }
    }
    merged
}

/// ¬(⋀ pos ∧ ⋀ ¬neg) = ⋁ (¬p) ∨ ⋁ n  — one single-literal clause per element.
pub(crate) fn neg_clause<T: Clone>(c: &Conj<T>) -> Vec<Conj<T>> {
    let mut out: Vec<Conj<T>> = Vec::with_capacity(c.pos.len() + c.neg.len());
    for p in &c.pos {
        out.push(Conj {
            pos: vec![],
            neg: vec![p.clone()],
        });
    }
    for n in &c.neg {
        out.push(Conj {
            pos: vec![n.clone()],
            neg: vec![],
        });
    }
    out
}

pub(crate) fn is_dnf_top<T>(d: &[Conj<T>]) -> bool {
    d.len() == 1 && d[0].is_top()
}

#[cfg(test)]
#[path = "dnf_test.rs"]
mod dnf_test;
