//! A type's repeated parts are written once by both renderers, and
//! writing each binding out gives back the full text.

use super::{ClosureTarget, Ty, TyCanon, Types};

fn doubling(types: &mut Types, depth: usize) -> Ty {
    let int = types.int();
    (0..depth).fold(int, |inner, _| types.tuple(&[inner, inner]))
}

/// The text a doubling tower of `depth` has written out in full.
fn full_tower(depth: usize) -> String {
    (1..depth).fold("{int, int}".to_string(), |inner, _| format!("{{{inner}, {inner}}}"))
}

fn canonical(types: &Types, ty: Ty) -> String {
    let labels = |target: ClosureTarget| format!("{target:?}");
    TyCanon::new(&labels).render(types, ty).to_string()
}

/// The canonical form opens with its fingerprint; the rest is the body.
fn canonical_body(types: &Types, ty: Ty) -> String {
    let text = canonical(types, ty);
    let (_, body) = text
        .split_once(' ')
        .expect("a canonical form is a fingerprint and a body");
    body.to_string()
}

/// Replaces each `$n` in `text` by its binding, outermost `let` first, giving
/// the text the type has written out in full.
fn written_out(text: &str) -> String {
    let Some(rest) = text.strip_prefix("let ") else {
        return text.to_string();
    };
    let (bindings, body) = rest.split_once(" in ").expect("a let has an `in`");
    let bodies: Vec<String> = bindings
        .split("; ")
        .enumerate()
        .map(|(index, binding)| {
            let (name, body) = binding.split_once(" = ").expect("a binding has `=`");
            assert_eq!(name, format!("${index}"), "bindings are numbered in order");
            body.to_string()
        })
        .collect();
    let mut expanded: Vec<String> = Vec::new();
    for body in &bodies {
        expanded.push(substitute(body, &expanded));
    }
    substitute(body, &expanded)
}

/// `text` with every `$n` replaced by `expanded[n]`, highest numbers first so
/// `$1` is never read inside `$10`.
fn substitute(text: &str, expanded: &[String]) -> String {
    (0..expanded.len()).rev().fold(text.to_string(), |text, index| {
        text.replace(&format!("${index}"), &expanded[index])
    })
}

/// The bound text says exactly what the written-out text says, so two types
/// that differ print differently.
#[test]
fn a_bound_display_writes_out_to_the_full_text() {
    let mut types = Types::new();
    let atom = types.atom_lit("v");
    let tower = doubling(&mut types, 6);
    let leaning = types.tuple(&[tower, atom]);
    let other = types.tuple(&[atom, tower]);

    let full = full_tower(6);
    assert_eq!(written_out(&types.display(&tower)), full);
    assert_eq!(written_out(&types.display(&leaning)), format!("{{{full}, :v}}"));
    assert_eq!(written_out(&types.display(&other)), format!("{{:v, {full}}}"));
    assert_ne!(types.display(&leaning), types.display(&other));
}

/// The canonical form binds the same way, and stays injective: written out,
/// it is the full canonical text, so two types that differ still differ.
#[test]
fn a_bound_canonical_form_writes_out_to_the_full_text() {
    let mut types = Types::new();
    let atom = types.atom_lit("v");
    let tower = doubling(&mut types, 6);
    let leaning = types.tuple(&[tower, atom]);
    let other = types.tuple(&[atom, tower]);

    let full = full_tower(6);
    assert!(canonical_body(&types, tower).starts_with("let "));
    assert_eq!(written_out(&canonical_body(&types, tower)), full);
    assert_eq!(written_out(&canonical_body(&types, leaning)), format!("{{{full}, :v}}"));
    assert_eq!(written_out(&canonical_body(&types, other)), format!("{{:v, {full}}}"));
    assert_ne!(canonical(&types, leaning), canonical(&types, other));
}

/// A union's clauses are ordered by their text, which names its shared
/// parts. The order, and so the canonical form, is the same whichever
/// clause the interner minted first.
#[test]
fn a_canonical_union_of_shared_parts_does_not_depend_on_mint_order() {
    let mut first = Types::new();
    let (a, b) = (first.atom_lit("a"), first.atom_lit("b"));
    let tower = doubling(&mut first, 5);
    let left = first.tuple(&[a, tower, tower]);
    let right = first.tuple(&[b, tower, tower]);
    let union = first.union(left, right);

    let mut second = Types::new();
    let (b2, a2) = (second.atom_lit("b"), second.atom_lit("a"));
    let tower2 = doubling(&mut second, 5);
    let right2 = second.tuple(&[b2, tower2, tower2]);
    let left2 = second.tuple(&[a2, tower2, tower2]);
    let union2 = second.union(right2, left2);

    assert_eq!(canonical(&first, union), canonical(&second, union2));
}

/// One sharing module serves both renderers, so where they write a type
/// alike they bind its repeated parts alike.
#[test]
fn display_and_the_canonical_form_bind_a_tower_alike() {
    let mut types = Types::new();
    let tower = doubling(&mut types, 8);

    assert!(types.display(&tower).starts_with("let "));
    assert_eq!(canonical_body(&types, tower), types.display(&tower));
}
