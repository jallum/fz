use super::*;

fn sm_with(name: &str, src: &str) -> (SourceMap, SourceVersion) {
    let mut sm = SourceMap::new();
    let f = sm.add_code(Some(name.to_string()), src.to_string());
    (sm, f)
}

#[test]
fn each_immutable_version_resolves_its_exact_source() {
    let mut sm = SourceMap::new();
    let a = sm.add_code(Some("a".to_string()), "one".to_string());
    let b = sm.add_code(Some("b".to_string()), "two".to_string());
    assert_ne!(a, b);
    assert_eq!(sm.name(a), Some("a"));
    assert_eq!(sm.code(a).bytes.as_ref(), "one");
    assert_eq!(sm.name(b), Some("b"));
    assert_eq!(sm.code(b).bytes.as_ref(), "two");
    assert_eq!(sm.code_count(), 2);
}

#[test]
fn equal_name_and_text_are_one_version() {
    let mut sm = SourceMap::new();
    let first = sm.add_code(Some("a".to_string()), "one".to_string());
    let edit = sm.add_code(Some("a".to_string()), "two".to_string());
    let revert = sm.add_code(Some("a".to_string()), "one".to_string());
    let other_name = sm.add_code(Some("b".to_string()), "one".to_string());
    let unnamed = sm.add_code::<String>(None, "one".to_string());
    let unnamed_again = sm.add_code::<String>(None, "one".to_string());
    assert_eq!(revert, first, "text already here keeps its version");
    assert_ne!(edit, first);
    assert_ne!(other_name, first, "the name is part of the entry");
    assert_ne!(unnamed, first);
    assert_eq!(unnamed_again, unnamed);
    assert_eq!(sm.code_count(), 4);
}

#[test]
fn unnamed_code_has_no_display_name() {
    let mut sm = SourceMap::new();
    let id = sm.add_code::<String>(None, "body".to_string());
    assert_eq!(sm.name(id), None);
}

#[test]
fn checked_span_accepts_only_ranges_owned_by_a_registered_version() {
    let (sm, version) = sm_with("t", "abc");
    assert_eq!(sm.checked_span(version.as_u32(), 0, 0), Some(Span::new(version, 0, 0)));
    assert_eq!(sm.checked_span(version.as_u32(), 3, 3), Some(Span::new(version, 3, 3)));
    assert_eq!(sm.checked_span(version.as_u32(), 1, 3), Some(Span::new(version, 1, 3)));
    assert_eq!(sm.checked_span(version.as_u32(), 2, 1), None);
    assert_eq!(sm.checked_span(version.as_u32(), 0, 4), None);
    assert_eq!(sm.checked_span(SourceVersion::NONE.as_u32(), 0, 0), None);
    assert_eq!(sm.checked_span(u32::MAX - 1, 0, 0), None);
}

#[test]
fn locate_first_line_first_col() {
    let (sm, f) = sm_with("t", "abc\ndef\n");
    let loc = sm.locate(Span::new(f, 0, 1));
    assert_eq!(loc.line, 1);
    assert_eq!(loc.col, 1);
    assert_eq!(loc.line_start, 0);
    assert_eq!(loc.line_end, 3);
}

#[test]
fn locate_second_line() {
    let (sm, f) = sm_with("t", "abc\ndef\n");
    let loc = sm.locate(Span::new(f, 5, 6));
    assert_eq!(loc.line, 2);
    assert_eq!(loc.col, 2);
    assert_eq!(loc.line_start, 4);
    assert_eq!(loc.line_end, 7);
}

#[test]
fn locate_at_eof_no_trailing_newline() {
    let (sm, f) = sm_with("t", "ab\nc");
    let loc = sm.locate(Span::new(f, 2, 3));
    assert_eq!(loc.line, 1);
    assert_eq!(loc.col, 3);
    assert_eq!(loc.line_start, 0);
    assert_eq!(loc.line_end, 2);
}

#[test]
fn locate_on_three_lines() {
    let (sm, f) = sm_with("t", "ab\ncd\nefgh");
    let loc = sm.locate(Span::new(f, 8, 13));
    assert_eq!(loc.line, 3);
    assert_eq!(loc.col, 3);
    assert_eq!(loc.line_start, 6);
    assert_eq!(loc.line_end, 10);
}

#[test]
fn multi_file_isolation() {
    let mut sm = SourceMap::new();
    let a = sm.add_code(Some("a".to_string()), "x\ny".to_string());
    let b = sm.add_code(Some("b".to_string()), "zz".to_string());
    let la = sm.locate(Span::new(a, 2, 3));
    let lb = sm.locate(Span::new(b, 1, 2));
    assert_eq!(la.source_version, a);
    assert_eq!(la.line, 2);
    assert_eq!(lb.source_version, b);
    assert_eq!(lb.line, 1);
}

#[test]
fn line_starts_cached_once() {
    let mut sm = SourceMap::new();
    let f = sm.add_code(Some("a".to_string()), "a\nb\nc".to_string());
    let l1 = sm.locate(Span::new(f, 2, 3));
    let l2 = sm.locate(Span::new(f, 2, 3));
    assert_eq!(l1, l2);
}

#[test]
fn locate_counts_columns_in_characters_not_bytes() {
    // `é` is two bytes; the `=` after it is byte offset 6 but the fifth character.
    let (sm, f) = sm_with("t", "café = 1");
    let loc = sm.locate(Span::new(f, 6, 7));
    assert_eq!(loc.col, 6);
    assert_eq!(loc.line_end, 9);
}

#[test]
fn line_span_covers_a_line_without_its_indent_or_newline() {
    let mut sm = SourceMap::new();
    let v = sm.add_code(Some("a.fz"), "one\n  two  \nthree");

    let two = sm.line_span(v, 2).expect("line 2 exists");
    assert_eq!((two.start, two.end), (6, 11));
    let three = sm.line_span(v, 3).expect("a last line without a newline exists");
    assert_eq!((three.start, three.end), (12, 17));
}

#[test]
fn line_span_of_a_line_the_file_lacks_is_none() {
    let mut sm = SourceMap::new();
    let v = sm.add_code(Some("a.fz"), "one\ntwo\n");

    assert!(sm.line_span(v, 0).is_none());
    assert!(sm.line_span(v, 4).is_none());
}

/// A message names a file as the user would from where they stand; the source's
/// own name is where it is.
#[test]
fn a_file_under_the_working_directory_is_shown_from_there() {
    let mut sm = SourceMap::new();
    let shown = |sm: &SourceMap, name: &str| {
        let mut sm = sm.clone();
        let version = sm.add_code(Some(name), "");
        assert_eq!(sm.name(version), Some(name));
        sm.display_name(version).map(str::to_string)
    };
    assert_eq!(shown(&sm, "/work/app/a.fz").as_deref(), Some("/work/app/a.fz"));
    sm.set_working_directory("/work/app".into());
    for (name, expected) in [
        ("/work/app/a.fz", "a.fz"),
        ("/work/app/lib/a.fz", "lib/a.fz"),
        ("/work/apple/a.fz", "/work/apple/a.fz"),
        ("/work/a.fz", "/work/a.fz"),
        ("lib/kernel.fz", "lib/kernel.fz"),
    ] {
        assert_eq!(shown(&sm, name).as_deref(), Some(expected));
    }
    let nameless = sm.add_code(None::<String>, "");
    assert_eq!(sm.display_name(nameless), None);
}
