//! Display helpers for interned descriptors.

use std::cell::RefCell;

use super::CallableValueKind;
use super::MapKey;
use super::Ty;
use super::TyCtx;
use super::axis::drop_empty_clauses;
use super::bits::basic_names;
use super::cell::ConsSig;
use super::conj::Conj;
use super::descr::Descr;
use super::sharing::{SharedWalk, Sharing, can_share, render_shared};
use super::sigs::{ArrowSig, ListSig, MapDomain, MapField, MapSig, ResourceSig, TupleSig};
use crate::finite_set::FiniteSet;

/// Display of a type by handle, so a recursive type can be written with its
/// binder and each repeated part is written once ([`super::sharing`]).
pub(crate) fn display_ty(cx: TyCtx<'_>, ty: &Ty) -> String {
    render_shared(&mut Render::new(cx), *ty)
}

/// One rendering. A member of a recursive type is written `μt. body` where it
/// is first reached, and as `t` wherever its own body reaches it again.
struct Render<'a> {
    cx: TyCtx<'a>,
    entered: RefCell<Vec<Ty>>,
    sharing: RefCell<Sharing>,
}

impl SharedWalk for Render<'_> {
    fn sharing(&mut self) -> &mut Sharing {
        self.sharing.get_mut()
    }

    fn walk(&mut self, ty: Ty) -> String {
        self.ty(&ty)
    }

    fn shared_body(&mut self, ty: Ty) -> String {
        self.descr(self.cx.descr(&ty))
    }
}

impl<'a> Render<'a> {
    fn new(cx: TyCtx<'a>) -> Self {
        Self {
            cx,
            entered: RefCell::new(Vec::new()),
            sharing: RefCell::default(),
        }
    }

    /// Whether a terminator is exactly `[]`: the list it ends is proper.
    fn is_empty_list(&self, last: Ty) -> bool {
        *self.cx.descr(&last) == Descr::empty_list()
    }

    fn ty(&self, ty: &Ty) -> String {
        if can_share(self.cx, *ty) {
            return self.shareable(*ty);
        }
        if !self.cx.recursion.is_member(*ty) {
            return self.descr(self.cx.descr(ty));
        }
        if let Some(depth) = self.entered.borrow().iter().position(|t| t == ty) {
            return binder_name(depth);
        }
        let depth = self.entered.borrow().len();
        self.entered.borrow_mut().push(*ty);
        let body = self.descr(self.cx.descr(ty));
        self.entered.borrow_mut().pop();
        format!("μ{}. {body}", binder_name(depth))
    }

    /// A compound type outside any recursion: what sharing writes for it, or
    /// its text.
    fn shareable(&self, ty: Ty) -> String {
        let replaced = self.sharing.borrow_mut().occurrence(ty);
        if let Some(text) = replaced {
            return text.to_string();
        }
        self.sharing.borrow_mut().enter(ty);
        let text = self.descr(self.cx.descr(&ty));
        self.sharing.borrow_mut().leave();
        text
    }

    fn descr(&self, d: &Descr) -> String {
        if d.looks_empty() {
            return "none".to_string();
        }
        if d.looks_full() {
            return "any".to_string();
        }
        let cx = self.cx;
        let mut parts = Vec::new();
        parts.extend(basic_names(d.basic).into_iter().map(str::to_string));
        append_axis(&mut parts, &d.atoms, "atom", |s| format!(":{}", s));
        append_axis(&mut parts, &d.opaques, "opaque", ToString::to_string);
        append_axis(&mut parts, &d.vars, "var", |id| cx.render_var(*id));
        parts.extend(d.tuples.iter().map(|c| self.tuple_clause(c)));
        parts.extend(d.lists.iter().map(|c| self.list_clause(c)));
        parts.extend(d.resources.iter().map(|c| self.resource_clause(c)));
        parts.extend(d.funcs.iter().map(|c| self.arrow_clause(c)));
        parts.extend(d.maps.iter().map(|c| self.map_clause(c)));
        brand_refinement(&d.brands, parts.join(" | "))
    }
}

/// The name of the binder entered at `depth`: `t`, `u`, ... `z`, then `t1`.
pub(super) fn binder_name(depth: usize) -> String {
    const NAMES: [&str; 7] = ["t", "u", "v", "w", "x", "y", "z"];
    match depth / NAMES.len() {
        0 => NAMES[depth].to_string(),
        round => format!("{}{round}", NAMES[depth % NAMES.len()]),
    }
}

/// A brand is a REFINEMENT of the structure beside it, not another member of
/// the union: `utf8(binary)` says "one of the binaries", where `binary | utf8`
/// would read as a supertype of `binary`. An unconstrained slot is the
/// unbranded case and adds nothing.
///
/// The one renderer for the slot: `display` here and `TyCanon`'s body both
/// call it, so the two surfaces cannot drift. `brands.values` is a `BTreeSet`,
/// so the name order is already deterministic.
pub(super) fn brand_refinement(brands: &FiniteSet<String>, body: String) -> String {
    if brands.is_any() {
        return body;
    }
    if brands.is_none() {
        // A refinement by no brand at all denotes nothing. Both callers render
        // `none` for an empty descriptor before reaching here.
        return "none".to_string();
    }
    let names: Vec<&str> = brands.values.iter().map(String::as_str).collect();
    let joined = names.join(" | ");
    match (brands.cofinite, names.len()) {
        (true, _) => format!("not({joined})({body})"),
        (false, 1) => format!("{joined}({body})"),
        (false, _) => format!("({joined})({body})"),
    }
}

fn append_axis<T, F>(parts: &mut Vec<String>, set: &FiniteSet<T>, top_name: &str, render: F)
where
    T: Ord + Clone,
    F: Fn(&T) -> String,
{
    if set.is_none() {
        return;
    }
    if set.is_any() {
        parts.push(top_name.to_string());
        return;
    }
    let rendered: Vec<String> = set.values.iter().map(render).collect();
    if set.cofinite {
        parts.push(format!("not({})", rendered.join(" | ")));
    } else {
        parts.push(rendered.join(" | "));
    }
}

impl Render<'_> {
    fn tuple_clause(&self, c: &Conj<TupleSig>) -> String {
        format_conj(c, "tuple", |sig| {
            let elems: Vec<String> = sig.elems.iter().map(|ty| self.ty(ty)).collect();
            sig.format_fields(&elems)
        })
    }

    /// A list clause, saying whether it holds `[]`. A proper list named by its
    /// element reads as Elixir's typespecs do: `[int]` may be empty and
    /// `[int, ...]` may not. Every other form is non-empty by its spelling --
    /// one cell `[h | t]`, a first cell kept apart `[head: h, cells: e]`, an
    /// improper list `[e, ... | last]` -- and is written beside `[]` when the
    /// clause admits it.
    fn list_clause(&self, c: &Conj<ListSig>) -> String {
        format_conj(c, "[any | any]", |sig| match (sig.empty, sig.cons) {
            (true, None) => "[]".to_string(),
            (false, None) => "nonempty([])".to_string(),
            (empty, Some(cons))
                if cons.tail().is_none() && cons.head() == cons.elem() && self.is_empty_list(cons.last()) =>
            {
                let more = if empty { "" } else { ", ..." };
                format!("[{}{more}]", self.ty(&cons.elem()))
            }
            (empty, Some(cons)) => or_empty(empty, self.non_empty_list_form(&cons)),
        })
    }

    /// The spelling of a list clause's cells, every one of which is non-empty.
    fn non_empty_list_form(&self, cons: &ConsSig) -> String {
        if let Some(tail) = cons.tail() {
            return format!("[{} | {}]", self.ty(&cons.head()), self.ty(&tail));
        }
        let end = if self.is_empty_list(cons.last()) {
            String::new()
        } else {
            format!(" | {}", self.ty(&cons.last()))
        };
        if cons.head() != cons.elem() {
            format!(
                "[head: {}, cells: {}{end}]",
                self.ty(&cons.head()),
                self.ty(&cons.elem())
            )
        } else {
            format!("[{}, ...{end}]", self.ty(&cons.elem()))
        }
    }

    fn resource_clause(&self, c: &Conj<ResourceSig>) -> String {
        format_conj(c, "resource(any)", |sig| format!("resource({})", self.ty(&sig.payload)))
    }

    fn arrow_clause(&self, c: &Conj<ArrowSig>) -> String {
        format_conj(c, "fun", |sig| {
            let args: Vec<String> = sig.args.iter().map(|ty| self.ty(ty)).collect();
            let base = elixir_arrow(&args, &self.ty(&sig.ret));
            match &sig.lit {
                Some(lit) => self.closure_lit_suffix(&base, lit),
                None => base,
            }
        })
    }

    /// Render a `ClosureLit`-bearing arrow's suffix so that distinct `ClosureLit`
    /// identities (which differ by `kind`, `fn_id`, and/or elementwise `captures`
    /// — see `ClosureLit`'s doc comment in `sigs.rs`) never collide on the same
    /// rendered string.
    ///
    /// `kind = FnRef` clauses always carry empty `captures` (a `ClosureLit`
    /// invariant), so the plain `#{fn_id}` suffix stays as it was — this keeps
    /// the overwhelmingly common case (a bare function reference) readable and
    /// unchanged. It is also why a `FnRef` literal is never ANONYMOUS: the erasure
    /// drops a capture-free literal whole instead of anonymising it, so the `#?` an
    /// erased brand renders as only ever appears in front of a `closure[...]`
    /// tail. `kind = Closure` clauses additionally render their captures
    /// structurally (never as raw interner ids) behind a `closure[...]` tag, so a
    /// `Closure` lit can never collide with a `FnRef` lit on the same `fn_id`,
    /// and two `Closure` lits on the same `fn_id` collide only if their captures
    /// also render identically.
    fn closure_lit_suffix(&self, base: &str, lit: &super::sigs::ClosureLit) -> String {
        let head = match lit.fn_id {
            Some(fn_id) => format!("{}#{}", base, fn_id.0),
            None => format!("{base}#?"),
        };
        match lit.kind {
            CallableValueKind::FnRef => head,
            CallableValueKind::Closure => {
                let caps: Vec<String> = lit.captures.iter().map(|ty| self.ty(ty)).collect();
                format!("{}closure[{}]", head, caps.join(", "))
            }
        }
    }

    /// A field that takes something away from every map is written as the maps
    /// it excludes: the maps whose `k` is absent or holds no atom are
    /// `not(%{k: atom})`, which is how a pattern or a literal's type puts it.
    fn map_clause(&self, c: &Conj<MapSig>) -> String {
        if c.pos.is_empty() && c.neg.is_empty() {
            return "map".to_string();
        }
        let mut parts = Vec::new();
        let mut exclusions = Vec::new();
        for sig in &c.pos {
            let (excluding, stated): (Vec<_>, Vec<_>) = sig
                .fields
                .iter()
                .map(|(key, field)| (key, field, self.excluded_by(sig, key, field)))
                .partition(|(_, _, excluded)| excluded.is_some());
            let says_more = !stated.is_empty() || sig.domains.tys().any(|ty| !self.cx.descr(&ty).is_full(self.cx));
            if says_more {
                parts.push(self.map_sig(sig, stated.into_iter().map(|(key, field, _)| (key, field))));
            }
            exclusions.extend(
                excluding
                    .into_iter()
                    .filter_map(|(key, _, excluded)| Some((key, excluded?)))
                    .map(|(key, excluded)| format!("not(%{{{}: {}}})", format_map_key(key), self.descr(&excluded))),
            );
        }
        parts.extend(exclusions);
        parts.extend(
            c.neg
                .iter()
                .map(|sig| format!("not({})", self.map_sig(sig, sig.fields.iter()))),
        );
        parts.join(" & ")
    }

    /// What `key` may not hold, when `field` is every value and absence less
    /// something: only such a type holds all but a few of the opaque kinds.
    fn excluded_by(&self, sig: &MapSig, key: &MapKey, field: &MapField) -> Option<Descr> {
        let held = self.cx.descr(&field.ty);
        let takes_from_every_value = held.opaques.cofinite || held.looks_empty();
        let every_value = self.cx.descr(&sig.domains[MapDomain::of_key(key)]);
        if !(field.optional && takes_from_every_value && every_value.is_full(self.cx)) {
            return None;
        }
        let mut excluded = Descr::any().diff(held);
        drop_empty_clauses(self.cx, &mut excluded, &|ty| self.cx.descr(ty).is_empty(self.cx));
        Some(excluded)
    }

    fn map_sig<'s>(&self, sig: &MapSig, stated: impl Iterator<Item = (&'s MapKey, &'s MapField)>) -> String {
        let module = super::sig_struct(self.cx, sig);
        let mut fields: Vec<String> = stated
            .filter(|(k, _)| module.is_none() || !super::is_struct_module_key(k))
            .map(|(k, field)| match field.optional {
                false => format!("{}: {}", format_map_key(k), self.ty(&field.ty)),
                true => format!("optional({}) => {}", format_map_key(k), self.ty(&field.ty)),
            })
            .collect();
        // A signature whose every domain says something holds only the keys
        // of the kinds it names, so the kinds it holds none of are left out.
        let holds_only_named_kinds = !sig.domains.iter().any(|(_, ty)| self.cx.descr(&ty).is_full(self.cx));
        fields.extend(
            sig.domains
                .iter()
                .filter(|(_, ty)| !self.cx.descr(ty).is_full(self.cx))
                .filter(|(_, ty)| !(holds_only_named_kinds && self.cx.descr(ty).is_empty(self.cx)))
                .map(|(domain, ty)| format!("{} => {}", domain.name(), self.ty(&ty))),
        );
        match &module {
            None => format!("%{{{}}}", fields.join(", ")),
            Some(name) => format!("%{}{{{}}}", name, fields.join(", ")),
        }
    }
}

/// Elixir's function type: the arrow sits inside the parentheses, and a
/// function of no arguments is `(-> R)`.
fn elixir_arrow(args: &[String], result: &str) -> String {
    match args {
        [] => format!("(-> {result})"),
        _ => format!("({} -> {result})", args.join(", ")),
    }
}

/// One clause, with `top` naming the clause that carries no factors at all.
///
/// That clause denotes every value of ITS kind, which is not `any` — the whole
/// descriptor is `any` only when all five axes carry it, and `display` has
/// already answered that case. So each axis names its top as the widest type a
/// user could write (`[any]`, `resource(any)`) or, where the surface has no
/// such spelling, as the kind's own name.
fn format_conj<T, F>(c: &Conj<T>, top: &str, render: F) -> String
where
    F: Fn(&T) -> String,
{
    if c.pos.is_empty() && c.neg.is_empty() {
        return top.to_string();
    }
    let mut parts: Vec<String> = c.pos.iter().map(&render).collect();
    parts.extend(c.neg.iter().map(|sig| format!("not({})", render(sig))));
    parts.join(" & ")
}

/// A non-empty list form, written beside `[]` when the clause admits it.
fn or_empty(empty: bool, cell: String) -> String {
    if empty { format!("([] | {cell})") } else { cell }
}

fn format_map_key(k: &MapKey) -> String {
    match k {
        MapKey::Atom(name) => format!(":{}", name),
        MapKey::Int(n) => n.to_string(),
    }
}
