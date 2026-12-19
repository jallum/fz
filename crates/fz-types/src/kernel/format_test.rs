use super::Types;

#[test]
fn a_positional_list_prints_its_empty_alternative() {
    let mut types = Types::new();
    let empty = types.empty_list();
    let marker = types.atom_lit("array");
    let saved = types.cons_cell(empty, empty);
    let frame = types.cons_cell(marker, saved);
    let optional = types.union(frame, empty);

    assert!(types.is_disjoint(&empty, &frame));
    assert!(!types.is_disjoint(&empty, &optional));
    assert_eq!(types.display(&frame), "[:array | [[] | []]]");
    assert_eq!(types.display(&optional), "([] | [:array | [[] | []]])");
}

fn doubling(types: &mut Types, depth: usize) -> super::Ty {
    let int = types.int();
    (0..depth).fold(int, |inner, _| types.tuple(&[inner, inner]))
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

/// A compound type repeated in a type is written once, as a binding, when
/// that is shorter than writing it out where it occurs; a small repeat stays
/// written out, so the common case reads as it always has.
#[test]
fn a_repeated_part_is_bound_only_where_that_is_shorter() {
    let mut types = Types::new();
    let small = doubling(&mut types, 2);
    let large = doubling(&mut types, 4);

    assert_eq!(types.display(&small), "{{int, int}, {int, int}}");
    assert_eq!(
        types.display(&large),
        "let $0 = {{int, int}, {int, int}} in {{$0, $0}, {$0, $0}}"
    );
}

/// The bound text says exactly what the written-out text says, so two types
/// that differ print differently.
#[test]
fn a_bound_rendering_writes_out_to_the_full_text() {
    let mut types = Types::new();
    let atom = types.atom_lit("v");
    let tower = doubling(&mut types, 6);
    let leaning = types.tuple(&[tower, atom]);
    let other = types.tuple(&[atom, tower]);

    let full = "{int, int}".to_string();
    let full = (1..6).fold(full, |inner, _| format!("{{{inner}, {inner}}}"));
    assert_eq!(written_out(&types.display(&tower)), full);
    assert_eq!(written_out(&types.display(&leaning)), format!("{{{full}, :v}}"));
    assert_eq!(written_out(&types.display(&other)), format!("{{:v, {full}}}"));
    assert_ne!(types.display(&leaning), types.display(&other));
}
