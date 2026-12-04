//! Existential witnesses for tuples whose sibling fields must agree.
//! Work in one coordinate per positive equality class. A negative
//! signature removes a tuple only when its domains AND its equalities
//! hold, so a survivor either misses its rectangle or violates a link.
use std::borrow::Cow;
use std::ops::ControlFlow;

use super::{Descr, Pieces, TupleSig, TyCtx, inhabited_pieces};
use crate::finite_set::FiniteSet;
use crate::kernel::attrs::{runtime_axes_are_value_sets, runtime_children_are_value_sets};
use crate::kernel::{capacity::capacity, conj::Conj, sigs::field_representatives};

type Edge = (usize, usize);

fn meet<'a>(prior: &mut Option<Cow<'a, Descr>>, field: &'a Descr) {
    match prior {
        Some(domain) if domain.as_ref() != field => *domain = Cow::Owned(domain.intersect(field)),
        Some(_) => {}
        None => *prior = Some(Cow::Borrowed(field)),
    }
}

struct Cut<'a> {
    fields: Vec<Cow<'a, Descr>>,
    links: Vec<Edge>,
}

pub(super) fn visit<V: Pieces<Descr>>(
    cx: TyCtx<'_>,
    clause: &Conj<TupleSig>,
    arity: usize,
    visitor: &mut V,
) -> ControlFlow<()> {
    let representatives = field_representatives(arity, clause.pos.iter().flat_map(|sig| sig.equal.iter().copied()));
    let mut group_count = 0;
    let mut groups = vec![0; arity];
    for (i, &anchor) in representatives.iter().enumerate() {
        groups[i] = if i == anchor {
            group_count += 1;
            group_count - 1
        } else {
            groups[anchor]
        };
    }

    let top = Descr::any();
    let mut upper = vec![None; arity];
    for sig in &clause.pos {
        for (i, field) in sig.elems.iter().enumerate() {
            meet(&mut upper[i], cx.descr(field));
        }
    }
    let upper: Vec<_> = upper.iter().map(|d| d.as_deref().unwrap_or(&top)).collect();
    if upper.iter().any(|d| d.is_empty(cx)) {
        return ControlFlow::Continue(());
    }

    let reading = RuntimeReading { cx, top: &top };
    let runtime: Vec<_> = upper.iter().map(|d| reading.envelope(d)).collect();
    let mut domains = vec![None; group_count];
    let mut widened_groups = vec![false; group_count];
    for (i, (runtime, view)) in runtime.iter().enumerate() {
        meet(&mut domains[groups[i]], runtime);
        widened_groups[groups[i]] |= *view != View::Exact;
    }
    let domains: Vec<_> = domains.iter().map(|d| d.as_deref().unwrap_or(&top)).collect();
    if domains.iter().any(|d| d.is_empty(cx)) {
        return ControlFlow::Continue(());
    }
    let mut cuts = Vec::new();
    'negative: for neg in clause.neg.iter().filter(|sig| sig.elems.len() == arity) {
        let mut fields = vec![None; group_count];
        for (i, (&group, field)) in groups.iter().zip(&neg.elems).enumerate() {
            let field = cx.descr(field);
            if widened_groups[group] || reading.view(field) != View::Exact {
                // Widened domains are upper bounds. Subtract a typed field
                // from them only when the original field already entails it.
                if !upper[i].is_subtype(cx, field) {
                    continue 'negative;
                }
            } else {
                meet(&mut fields[group], field);
            }
        }
        let fields: Vec<_> = fields
            .into_iter()
            .map(|domain| domain.unwrap_or(Cow::Borrowed(&top)))
            .collect();
        if fields
            .iter()
            .zip(&domains)
            .any(|(field, domain)| field.is_disjoint(cx, domain))
        {
            continue;
        }
        let mut links: Vec<_> = neg
            .equal
            .iter()
            .filter_map(|&(a, b)| {
                let (a, b) = (groups[a], groups[b]);
                (a != b).then_some((a.min(b), a.max(b)))
            })
            .collect();
        links.sort_unstable();
        links.dedup();
        cuts.push(Cut { fields, links });
    }
    let mut projected = Survivors {
        cx,
        groups: &groups,
        upper: &upper,
        views: &runtime.iter().map(|(_, view)| *view).collect::<Vec<_>>(),
        edges: Vec::new(),
        visitor,
    };
    projected.subtract(&domains, &cuts, &mut Vec::new())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum View {
    Exact,
    EraseBrand,
    Unknown,
}

struct RuntimeReading<'a, 't> {
    cx: TyCtx<'t>,
    top: &'a Descr,
}

impl<'a, 't> RuntimeReading<'a, 't> {
    fn envelope<'d>(&self, field: &'d Descr) -> (Cow<'d, Descr>, View)
    where
        'a: 'd,
    {
        let view = self.view(field);
        let envelope = match view {
            View::Exact => Cow::Borrowed(field),
            View::EraseBrand => {
                let mut runtime = field.clone();
                runtime.brands = FiniteSet::any();
                Cow::Owned(runtime)
            }
            View::Unknown if field.opaques.is_none() && field.vars.is_none() => Cow::Owned(kind_envelope(field)),
            View::Unknown => Cow::Borrowed(self.top),
        };
        (envelope, view)
    }

    fn view(&self, field: &Descr) -> View {
        if field.looks_full() || field.looks_empty() {
            View::Exact
        } else if !runtime_axes_are_value_sets(field) || !runtime_children_are_value_sets(self.cx, field) {
            // A borrowed descriptor cannot rewrite interned descendants.
            // Preserve the runtime kinds when widening nested nominal data.
            View::Unknown
        } else if field.brands.is_any() {
            View::Exact
        } else {
            View::EraseBrand
        }
    }
}

fn kind_envelope(field: &Descr) -> Descr {
    fn widen<S>(axis: &mut Vec<Conj<S>>) {
        if !axis.is_empty() {
            *axis = vec![Conj::top()];
        }
    }

    let mut runtime = field.clone();
    runtime.brands = FiniteSet::any();
    widen(&mut runtime.tuples);
    widen(&mut runtime.lists);
    widen(&mut runtime.resources);
    widen(&mut runtime.funcs);
    widen(&mut runtime.maps);
    runtime
}

struct Survivors<'a, 't, V> {
    cx: TyCtx<'t>,
    groups: &'a [usize],
    upper: &'a [&'a Descr],
    views: &'a [View],
    edges: Vec<Edge>,
    visitor: &'a mut V,
}

impl<V: Pieces<Descr>> Survivors<'_, '_, V> {
    fn subtract<'a>(
        &mut self,
        domains: &[&Descr],
        cuts: &'a [Cut<'a>],
        rectangles: &mut Vec<Vec<&'a Descr>>,
    ) -> ControlFlow<()> {
        let Some((cut, rest)) = cuts.split_first() else {
            return inhabited_pieces(self.cx, domains, rectangles, self);
        };
        if cut.links.iter().any(|edge| self.edges.contains(edge)) {
            return self.subtract(domains, rest, rectangles);
        }
        rectangles.push(cut.fields.iter().map(|d| d.as_ref()).collect());
        self.subtract(domains, rest, rectangles)?;
        rectangles.pop();
        for &edge in &cut.links {
            self.edges.push(edge);
            self.subtract(domains, rest, rectangles)?;
            self.edges.pop();
        }
        ControlFlow::Continue(())
    }
}

impl<V: Pieces<Descr>> Pieces<Descr> for Survivors<'_, '_, V> {
    fn count_step(cx: TyCtx<'_>) {
        V::count_step(cx);
    }
    fn piece(&mut self, _product: &[&Descr], piece: &[&Descr]) -> ControlFlow<()> {
        let mut emit = |domains: &[&Descr]| {
            let fields: Vec<_> = self
                .groups
                .iter()
                .zip(self.upper)
                .zip(self.views)
                .map(|((&group, &upper), view)| match view {
                    View::Exact => Cow::Borrowed(domains[group]),
                    View::EraseBrand => Cow::Owned(upper.intersect(domains[group])),
                    View::Unknown => Cow::Borrowed(upper),
                })
                .collect();
            self.visitor
                .piece(self.upper, &fields.iter().map(Cow::as_ref).collect::<Vec<_>>())
        };
        if self.edges.is_empty() {
            return emit(piece);
        }
        let mut participants: Vec<_> = self.edges.iter().flat_map(|&(a, b)| [a, b]).collect();
        participants.sort_unstable();
        participants.dedup();
        let domains: Vec<_> = participants.iter().map(|&g| piece[g]).collect();
        let cells = membership_cells(self.cx, &domains);
        let neighbors: Vec<Vec<usize>> = participants
            .iter()
            .map(|&g| {
                self.edges
                    .iter()
                    .filter(|&&(_, b)| b == g)
                    .map(|&(a, _)| participants.binary_search(&a).expect("edge participant"))
                    .collect()
            })
            .collect();
        // An unresolved cardinality cannot prove that witnesses ran out.
        // Permit up to one witness per participating group in that case.
        let capacity: Vec<_> = cells
            .iter()
            .map(|cell| capacity(self.cx, &cell.domain, participants.len()).unwrap_or(participants.len()))
            .collect();
        let mut chosen = piece.to_vec();
        assign(&cells, &capacity, &neighbors, &mut Vec::new(), &mut |assignment| {
            for (&g, &(cell, _)) in participants.iter().zip(assignment) {
                chosen[g] = &cells[cell].domain;
            }
            emit(&chosen)
        })
    }
}

struct Cell {
    domain: Descr,
    members: Vec<usize>,
}

// Each cell has the same membership in every block domain, so its
// inhabitants are interchangeable for projection and distinctness.
fn membership_cells(cx: TyCtx<'_>, domains: &[&Descr]) -> Vec<Cell> {
    let mut cells: Vec<Cell> = Vec::new();
    for (index, &domain) in domains.iter().enumerate() {
        let mut next = Vec::new();
        let mut remaining = domain.clone();
        for cell in cells {
            let common = cell.domain.intersect(domain);
            if common.is_empty(cx) {
                next.push(cell);
                continue;
            }
            remaining = remaining.diff(&cell.domain);
            let left = cell.domain.diff(domain);
            let mut both = cell.members;
            if !left.is_empty(cx) {
                next.push(Cell {
                    domain: left,
                    members: both.clone(),
                });
            }
            both.push(index);
            next.push(Cell {
                domain: common,
                members: both,
            });
        }
        if !remaining.is_empty(cx) {
            next.push(Cell {
                domain: remaining,
                members: vec![index],
            });
        }
        cells = next;
    }
    cells
}

// Within one cell only equality is observable. Try each already used value
// and at most one fresh value; their actual names do not matter.
fn assign(
    cells: &[Cell],
    capacity: &[usize],
    neighbors: &[Vec<usize>],
    chosen: &mut Vec<(usize, usize)>,
    emit: &mut impl FnMut(&[(usize, usize)]) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let block = chosen.len();
    if block == neighbors.len() {
        return emit(chosen);
    }
    for (i, _) in cells
        .iter()
        .enumerate()
        .filter(|(_, cell)| cell.members.contains(&block))
    {
        let used = chosen
            .iter()
            .filter_map(|&(c, v)| (c == i).then_some(v + 1))
            .max()
            .unwrap_or(0);
        for value in 0..(used + 1).min(capacity[i]) {
            if neighbors[block].iter().any(|&n| chosen[n] == (i, value)) {
                continue;
            }
            chosen.push((i, value));
            assign(cells, capacity, neighbors, chosen, emit)?;
            chosen.pop();
        }
    }
    ControlFlow::Continue(())
}
