//! Display helpers for interned descriptors.

use std::cell::RefCell;

use super::CallableValueKind;
use super::MapKey;
use super::Ty;
use super::TyCtx;
use super::bits::basic_names;
use super::conj::Conj;
use super::descr::Descr;
use super::sigs::{ArrowSig, ListSig, MapSig, ResourceSig, TupleSig};
use crate::fast_hash::{HashMap, HashSet};
use crate::finite_set::FiniteSet;

/// Display of a type by handle, so a recursive type can be written with its
/// binder and a shared one is written once.
///
/// A compound type that occurs in more than one place is bound and named
/// wherever it occurs when that makes the text shorter than writing it out
/// at each place, so the text grows with the type's distinct handles rather
/// than with the tree they unfold to:
///
/// ```text
/// let $0 = {{int, int}, {int, int}} in {{$0, $0}, {$0, $0}}
/// ```
///
/// Bindings are numbered in the order their bodies finish, so every body
/// names only bindings before it. A type whose repeated parts are shorter
/// written out is written as before, without `let`.
pub(crate) fn display_ty(cx: TyCtx<'_>, ty: &Ty) -> String {
    let counting = Render::new(cx, Sharing::Count(RefCell::default()));
    counting.ty(ty);
    let Sharing::Count(counts) = counting.sharing else {
        unreachable!("the counting rendering counts")
    };
    let occurrences = counts.into_inner().into_iter().filter(|(_, n)| *n > 1).collect();
    Render::new(
        cx,
        Sharing::Bind {
            occurrences,
            written_out: RefCell::default(),
            names: RefCell::default(),
            bindings: RefCell::default(),
        },
    )
    .document(ty)
}

/// How a rendering treats a compound type it meets more than once.
enum Sharing {
    /// Counts how often each compound type is written. One met again is not
    /// walked again, so counting costs the distinct handles.
    Count(RefCell<HashMap<Ty, usize>>),
    /// Writes a type that occurs in more than one place once, as a binding,
    /// and names it wherever it occurs, unless writing it out is shorter.
    Bind {
        /// How many places each compound type occurs in, where that is more
        /// than one.
        occurrences: HashMap<Ty, usize>,
        /// The repeated types found shorter written out.
        written_out: RefCell<HashSet<Ty>>,
        names: RefCell<HashMap<Ty, usize>>,
        bindings: RefCell<Vec<String>>,
    },
}

/// One rendering. A member of a recursive type is written `μt. body` where it
/// is first reached, and as `t` wherever its own body reaches it again.
struct Render<'a> {
    cx: TyCtx<'a>,
    entered: RefCell<Vec<Ty>>,
    sharing: Sharing,
}

impl<'a> Render<'a> {
    fn new(cx: TyCtx<'a>, sharing: Sharing) -> Self {
        Self {
            cx,
            entered: RefCell::new(Vec::new()),
            sharing,
        }
    }

    /// The whole text: the type, behind the bindings it names.
    fn document(&self, ty: &Ty) -> String {
        let text = self.ty(ty);
        let Sharing::Bind { bindings, .. } = &self.sharing else {
            return text;
        };
        let bindings = bindings.take();
        if bindings.is_empty() {
            return text;
        }
        format!("let {} in {text}", bindings.join("; "))
    }

    /// Whether a terminator is exactly `[]`: the list it ends is proper.
    fn is_empty_list(&self, last: Ty) -> bool {
        *self.cx.descr(&last) == Descr::empty_list()
    }

    fn ty(&self, ty: &Ty) -> String {
        if !self.cx.recursion.is_member(*ty) {
            return self.non_member(ty);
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

    /// A type outside any recursion. It cannot reach a binder above it, so its
    /// text is the same wherever it is written and can be bound.
    fn non_member(&self, ty: &Ty) -> String {
        let d = self.cx.descr(ty);
        if d.children().next().is_none() {
            return self.descr(d);
        }
        match &self.sharing {
            Sharing::Count(counts) => {
                let seen = {
                    let mut counts = counts.borrow_mut();
                    let count = counts.entry(*ty).or_default();
                    *count += 1;
                    *count > 1
                };
                if seen { String::new() } else { self.descr(d) }
            }
            Sharing::Bind {
                occurrences,
                written_out,
                ..
            } => match occurrences.get(ty) {
                Some(&places) if !written_out.borrow().contains(ty) => self.shared(ty, places),
                _ => self.descr(d),
            },
        }
    }

    /// A type that occurs in `places` places: its name, binding it the first
    /// time, or its text where that is shorter than a binding. A binding's
    /// body is written outside every binder, which it cannot reach; text
    /// written out is written where it stands, as any other type is.
    fn shared(&self, ty: &Ty, places: usize) -> String {
        let Sharing::Bind {
            names,
            bindings,
            written_out,
            ..
        } = &self.sharing
        else {
            unreachable!("only the binding rendering names shared types")
        };
        if let Some(name) = names.borrow().get(ty) {
            return format!("${name}");
        }
        let outer = self.entered.take();
        let body = self.descr(self.cx.descr(ty));
        self.entered.replace(outer);
        let next = bindings.borrow().len();
        let name = format!("${next}");
        if places * body.len() <= bound_length(&name, body.len(), places, next == 0) {
            written_out.borrow_mut().insert(*ty);
            return self.descr(self.cx.descr(ty));
        }
        names.borrow_mut().insert(*ty, next);
        bindings.borrow_mut().push(format!("{name} = {body}"));
        name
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

/// The text a type of `body` bytes costs when bound as `name` and named in
/// `places` places: its binding, its separator (or the `let … in` around the
/// first binding), and each place's name.
fn bound_length(name: &str, body: usize, places: usize, first: bool) -> usize {
    let binding = name.len() + " = ".len() + body;
    let separator = if first { "let  in ".len() } else { "; ".len() };
    binding + separator + places * name.len()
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

    fn list_clause(&self, c: &Conj<ListSig>) -> String {
        format_conj(c, "[any | any]", |sig| match (sig.empty, sig.cons) {
            (true, None) => "[]".to_string(),
            (empty, Some(cons)) if let Some(tail) = cons.tail => {
                let cell = format!("[{} | {}]", self.ty(&cons.head), self.ty(&tail));
                if empty { format!("([] | {cell})") } else { cell }
            }
            (_, Some(cons)) if cons.head != cons.elem => {
                let last = if self.is_empty_list(cons.last) {
                    String::new()
                } else {
                    format!(" | {}", self.ty(&cons.last))
                };
                format!(
                    "[head: {}, cells: {}{}]",
                    self.ty(&cons.head),
                    self.ty(&cons.elem),
                    last
                )
            }
            (_, Some(cons)) if self.is_empty_list(cons.last) => format!("[{}]", self.ty(&cons.elem)),
            (_, Some(cons)) => format!("[{} | {}]", self.ty(&cons.elem), self.ty(&cons.last)),
            (false, None) => "nonempty([])".to_string(),
        })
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

    fn map_clause(&self, c: &Conj<MapSig>) -> String {
        format_conj(c, "map", |sig| {
            let module = super::sig_struct(self.cx, sig);
            let mut fields: Vec<String> = sig
                .fields
                .iter()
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
        })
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

fn format_map_key(k: &MapKey) -> String {
    match k {
        MapKey::Atom(name) => format!(":{}", name),
        MapKey::Int(n) => n.to_string(),
    }
}
