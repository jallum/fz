//! Resolver-layer tests for the builtin type-constructor registry: each
//! nullary scalar must resolve to the exact same `Ty` a hand-built call to
//! the corresponding `Types` method produces, and a nullary name applied
//! with arguments must fail with the registry's uniform arity error.

use super::type_expr::{TypeExprError, parse_type_expr};
use super::types::MapKey;
use super::{Namespace, Ty, Types, World};
use crate::ast::{SpecDecl, TypeExprBody};
use crate::parser::lexer::{Lexer, Tok};
use crate::telemetry::ConfiguredTelemetry;

fn resolve(tel: &ConfiguredTelemetry, world: &mut World, src: &str) -> Result<Ty, TypeExprError> {
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("<test>"), src);
    let tokens = Lexer::with_source_version_and_name(src, version, "<test>")
        .tokenize(tel)
        .expect("fragment lexes");
    let expr = parse_type_expr(&tokens)?;
    world.resolve_type_expr(Namespace::default(), &expr)
}

type ScalarBuilder = fn(&mut Types) -> Ty;

#[test]
fn nullary_scalars_resolve_to_the_same_ty_as_the_direct_types_call() {
    let tel = ConfiguredTelemetry::new();

    let cases: &[(&str, ScalarBuilder)] = &[
        ("nil", |t| t.nil()),
        ("boolean", |t| t.bool()),
        ("integer", |t| t.int()),
        ("float", |t| t.float()),
        ("c_pointer", |t| t.c_pointer()),
        ("binary", |t| t.str_t()),
        ("atom", |t| t.atom()),
        ("any", |t| t.any()),
        ("term", |t| t.any()),
        ("dynamic", |t| t.any()),
        ("byte", |t| t.int()),
        ("none", |t| t.none()),
        ("no_return", |t| t.none()),
        ("neg_integer", |t| t.int()),
        ("non_neg_integer", |t| t.int()),
        ("pos_integer", |t| t.int()),
        ("nonempty_list", |t| {
            let any = t.any();
            t.non_empty_list(any)
        }),
        ("utf8", |t| {
            let inner = t.str_t();
            t.mint_brand(inner, "utf8")
        }),
        ("pid", |t| t.pid()),
        ("reference", |t| t.reference()),
        ("map", |t| t.map_top()),
    ];

    for (name, expect_ty) in cases {
        let mut world = World::new();
        let resolved = resolve(&tel, &mut world, name).expect("nullary builtin resolves");

        let mut expect = Types::new();
        let expected = expect_ty(&mut expect);

        // Compare through display rather than raw ids: each `World`/`Types`
        // owns its own interner, so this is a format-agnostic structural
        // check that the registry mints the same type as the direct call —
        // the same technique `compiler2_resolve_spec_...` in world_test.rs
        // uses.
        assert_eq!(
            world.types_mut().display(&resolved),
            expect.display(&expected),
            "`{name}` should resolve to the same Ty the direct Types call produces",
        );
    }
}

#[test]
fn builtin_opaque_source_names_resolve_to_closed_builtin_identities() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    for (name, builtin) in [
        ("pid", super::types::BuiltinOpaque::Pid),
        ("reference", super::types::BuiltinOpaque::Ref),
        ("c_pointer", super::types::BuiltinOpaque::CPointer),
    ] {
        let resolved = resolve(&tel, &mut world, name).expect("builtin opaque resolves");
        assert_eq!(world.types_mut().builtin_opaque_singleton(&resolved), Some(builtin));
        assert_eq!(world.types_mut().opaque_singleton(&resolved), None);
    }
}

#[test]
fn a_nullary_builtin_applied_with_arguments_reports_the_uniform_arity_error() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "integer(nil)")
        .expect_err("a nullary builtin applied with an argument should fail to resolve");

    assert_eq!(error.msg, "expected 0 type argument(s), got 1 `integer`");
}

/// Elixir's typespecs know only `dynamic()`; the gradual `dynamic(T)` of its
/// type checker is not a typespec, and Elixir refuses it as an undefined type.
#[test]
fn dynamic_takes_no_type_argument() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "dynamic(integer)")
        .expect_err("dynamic applied with an argument should fail to resolve");

    assert_eq!(error.msg, "expected 0 type argument(s), got 1 `dynamic`");
}

#[test]
fn compact_c_pointer_spelling_is_not_a_builtin_alias() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "cpointer")
        .expect_err("the legacy spelling should fail rather than silently alias c_pointer");

    assert_eq!(error.msg, "unknown type name `cpointer`");
}

/// The bottom type has Elixir's name, `none`; fz's former `never` is gone.
#[test]
fn the_bottom_type_is_named_none_and_never_is_unknown() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "never").expect_err("`never` is not a type name");

    assert_eq!(error.msg, "unknown type name `never`");
}

/// `nonempty_list(T)` is the lists of `T` that have at least one element, so
/// it admits `[T]` minus the empty list and nothing else.
#[test]
fn nonempty_list_is_list_without_the_empty_list() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let nonempty = resolve(&tel, &mut world, "nonempty_list(integer)").expect("nonempty_list(T) resolves");
    let list = resolve(&tel, &mut world, "list(integer)").expect("list(T) resolves");
    let types = world.types_mut();
    let empty = types.empty_list();
    let list_minus_empty = types.difference(list, empty);

    assert!(types.is_equivalent(&nonempty, &list_minus_empty));
}

/// `[T]` (structural), `list(T)`, and bare `list` (defaulting the element to
/// `any`) are three syntaxes that must resolve to the identical target `Ty` —
/// the concordance this registry entry exists to prove.
#[test]
fn list_bracket_and_named_forms_resolve_to_the_same_ty() {
    let tel = ConfiguredTelemetry::new();

    let mut world = World::new();
    let bracket = resolve(&tel, &mut world, "[integer]").expect("[T] resolves");
    let named = resolve(&tel, &mut world, "list(integer)").expect("list(T) resolves");
    assert_eq!(
        world.types_mut().display(&bracket),
        world.types_mut().display(&named),
        "`[integer]` and `list(integer)` should resolve to the same Ty"
    );

    let mut world = World::new();
    let bracket_any = resolve(&tel, &mut world, "[any]").expect("[any] resolves");
    let bare = resolve(&tel, &mut world, "list").expect("bare list resolves");
    assert_eq!(
        world.types_mut().display(&bracket_any),
        world.types_mut().display(&bare),
        "`[any]` and bare `list` should resolve to the same Ty"
    );
}

/// `[]` in type position is the empty-LIST type (Elixir typespec parity:
/// `[]` denotes the empty list, `nil` denotes the atom). It must resolve to
/// `Types::empty_list()`, not `Types::nil()` — a different axis (list vs.
/// atom) with a different runtime `ValueKind` tag (LIST vs. ATOM).
#[test]
fn empty_list_brackets_resolve_to_the_empty_list_type_not_nil() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let resolved = resolve(&tel, &mut world, "[]").expect("`[]` resolves");

    let mut expect = Types::new();
    let expected = expect.empty_list();

    assert_eq!(
        world.types_mut().display(&resolved),
        expect.display(&expected),
        "`[]` in type position should resolve to `Types::empty_list()`",
    );

    let mut nil_world = World::new();
    let nil_ty = nil_world.types_mut().nil();
    assert_ne!(
        world.types_mut().display(&resolved),
        nil_world.types_mut().display(&nil_ty),
        "`[]` (empty-list type) must be distinct from `nil` (the atom)",
    );
}

#[test]
fn empty_list_constructor_names_the_same_type_as_brackets() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let named = resolve(&tel, &mut world, "empty_list()").expect("empty_list() resolves");
    let brackets = resolve(&tel, &mut world, "[]").expect("brackets resolve");

    assert_eq!(named, brackets);
}

#[test]
fn reference_replaces_the_old_builtin_spelling() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let reference = resolve(&tel, &mut world, "reference()").expect("reference() resolves");
    assert_eq!(world.types_mut().display(&reference), "reference");

    let error = resolve(&tel, &mut world, "ref()").expect_err("ref() requires a user declaration");
    assert_eq!(error.msg, "unknown type name `ref`");
}

#[test]
fn non_empty_list_constructor_respects_the_written_tail() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let improper = resolve(&tel, &mut world, "non_empty_list(integer, :end)").expect("improper list resolves");
    let proper = resolve(&tel, &mut world, "non_empty_list(integer, [])").expect("proper list resolves");
    let either = resolve(&tel, &mut world, "non_empty_list(integer, [] | :end)").expect("mixed list resolves");
    let types = world.types_mut();
    let int = types.int();
    let end = types.atom_lit("end");
    let empty = types.empty_list();
    let proper_cell = types.cons_cell(int, empty);
    let improper_cell = types.cons_cell(int, end);
    let both = types.union(proper, improper);

    let proper_list = types.non_empty_list(int);

    assert!(types.is_equivalent(&proper, &proper_list));
    assert!(types.is_subtype(&improper_cell, &improper));
    assert!(types.is_disjoint(&proper_cell, &improper));
    assert!(types.is_disjoint(&empty, &either));
    assert!(types.is_equivalent(&either, &both));
}

/// `resource(T)` resolves exactly as it did before the registry migration:
/// a payload type wrapped by `Types::resource`.
#[test]
fn resource_with_one_argument_resolves_as_before() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let resolved = resolve(&tel, &mut world, "resource(integer)").expect("resource(T) resolves");

    let mut expect = Types::new();
    let inner = expect.int();
    let expected = expect.resource(inner);

    assert_eq!(
        world.types_mut().display(&resolved),
        expect.display(&expected),
        "`resource(integer)` should resolve to `Types::resource(integer)`"
    );
}

/// Before this migration, `resource(A, B)` silently dropped `B` (the
/// `NameClass::Resource` arm took only `arg_tys.into_iter().next()`). The
/// registry's uniform arity check now diagnoses the extra argument instead
/// of truncating it — the one intended behavior change in this fold.
#[test]
fn resource_with_two_arguments_now_errors_instead_of_silently_dropping_the_second() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "resource(integer, boolean)")
        .expect_err("resource with two type arguments should now fail to resolve");

    assert_eq!(error.msg, "expected 0 to 1 type argument(s), got 2 `resource`");
}

/// Bare `resource` (no type arguments) resolved before this migration too —
/// the old `NameClass::Resource` arm had the identical `unwrap_or_else(any)`
/// fallback as `list` — so it keeps resolving, defaulting the payload to
/// `any`, under `Arity::Range(0, 1)`.
#[test]
fn bare_resource_resolves_with_an_any_payload() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let resolved = resolve(&tel, &mut world, "resource").expect("bare resource resolves");

    let mut expect = Types::new();
    let any = expect.any();
    let expected = expect.resource(any);

    assert_eq!(
        world.types_mut().display(&resolved),
        expect.display(&expected),
        "bare `resource` should resolve to `Types::resource(any)`"
    );
}

#[test]
fn a_structural_map_type_resolves_to_the_same_ty_as_a_hand_built_exact_map() {
    // `%{ok: integer, err: atom}` — parity with `[T]` for lists: the
    // structural map form must land on the exact same `Ty` as constructing
    // the map directly through `Types::map`.
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let resolved = resolve(&tel, &mut world, "%{ok: integer, err: atom}").expect("structural map resolves");

    let mut expect = Types::new();
    let ok_ty = expect.int();
    let err_ty = expect.atom();
    let expected = expect.map(&[
        (MapKey::Atom("ok".to_string()), ok_ty),
        (MapKey::Atom("err".to_string()), err_ty),
    ]);

    assert_eq!(
        world.types_mut().display(&resolved),
        expect.display(&expected),
        "`%{{ok: integer, err: atom}}` should resolve to the same Ty as a hand-built `types.map`",
    );
}

#[test]
fn an_int_keyed_map_type_resolves_using_the_literal_int_key() {
    // `%{1 => atom}` — an int key, read straight off the syntactic literal
    // (the lattice keeps no numeric singletons, so this cannot round-trip
    // through a resolved `Ty`).
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let resolved = resolve(&tel, &mut world, "%{1 => atom}").expect("int-keyed map resolves");

    let mut expect = Types::new();
    let value_ty = expect.atom();
    let expected = expect.map(&[(MapKey::Int(1), value_ty)]);

    assert_eq!(
        world.types_mut().display(&resolved),
        expect.display(&expected),
        "`%{{1 => atom}}` should resolve to the same Ty as a hand-built `types.map` keyed by `MapKey::Int(1)`",
    );
}

/// Whether two type sources denote the same type, resolved in one world.
fn same_type(left: &str, right: &str) -> bool {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let left = resolve(&tel, &mut world, left).expect("left resolves");
    let right = resolve(&tel, &mut world, right).expect("right resolves");
    world.types_mut().is_equivalent(&left, &right)
}

/// Whether the type of `left` is a subtype of the type of `right`.
fn within(left: &str, right: &str) -> bool {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let left = resolve(&tel, &mut world, left).expect("left resolves");
    let right = resolve(&tel, &mut world, right).expect("right resolves");
    world.types_mut().is_subtype(&left, &right)
}

#[test]
fn a_map_type_key_may_be_a_kind_of_key() {
    // `%{binary => integer}` reads as optional pairs: a binary key, when
    // present, holds an integer. It is not the open map and not the empty map.
    assert!(within("%{binary => integer}", "map"));
    assert!(!within("map", "%{binary => integer}"));
    assert!(!same_type("%{binary => integer}", "%{}"));
}

#[test]
fn a_map_type_key_union_names_one_domain_per_kind() {
    assert!(same_type(
        "%{(binary | integer) => atom}",
        "%{binary => atom, integer => atom}",
    ));
}

#[test]
fn an_atom_union_key_names_optional_fields() {
    assert!(same_type(
        "%{(:a | :b) => integer}",
        "%{optional(:a) => integer, optional(:b) => integer}",
    ));
}

#[test]
fn optional_and_required_wrappers_set_whether_a_field_may_be_absent() {
    assert!(same_type("%{required(:x) => integer}", "%{x: integer}"));
    assert!(!same_type("%{optional(:x) => integer}", "%{x: integer}"));
    assert!(within("%{x: integer}", "%{optional(:x) => integer}"));
    assert!(!within("%{optional(:x) => integer}", "%{x: integer}"));
}

#[test]
fn a_required_field_and_an_optional_field_mix_in_one_map_type() {
    assert!(within(
        "%{optional(:array_start) => (term -> term), required(:x) => integer}",
        "%{x: integer}"
    ));
}

#[test]
fn a_type_variable_is_not_a_kind_of_map_key() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "%{k => atom}").expect_err("a type variable key is refused");

    assert!(
        error.msg.contains("not a kind of key"),
        "expected a key-kind diagnostic, got: {}",
        error.msg
    );
}

#[test]
fn an_empty_map_type_resolves_to_the_exact_empty_map() {
    // `%{}` — chosen to denote the exact empty-map type (parity with how
    // `%{}` denotes the empty map value), not the unconstrained `map_top`.
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let resolved = resolve(&tel, &mut world, "%{}").expect("empty map resolves");

    let mut expect = Types::new();
    let expected = expect.map(&[]);

    assert_eq!(
        world.types_mut().display(&resolved),
        expect.display(&expected),
        "`%{{}}` should resolve to the exact empty-map Ty, not `map_top`",
    );
}

/// `map` applied with a type argument must fail the same uniform arity
/// check every other nullary builtin does — the named `map` constructor is
/// nullary-only; a homogeneous `map(k, v)` is a separate, unauthorized
/// question.
#[test]
fn map_with_a_type_argument_reports_the_uniform_arity_error() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error =
        resolve(&tel, &mut world, "map(integer)").expect_err("nullary `map` applied with an argument should fail");

    assert_eq!(error.msg, "expected 0 type argument(s), got 1 `map`");
}

/// `tuple` is the named counterpart to the structural `{T, U}`: the top of
/// the tuple axis, every tuple of every arity.
#[test]
fn bare_tuple_resolves_to_the_tuple_top() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let ty = resolve(&tel, &mut world, "tuple").expect("`tuple` is a builtin constructor name");

    let t = world.types_mut();
    let expected = t.tuple_top();
    assert_eq!(ty, expected);
    let pair = {
        let int = t.int();
        t.tuple(&[int, int])
    };
    assert!(t.is_subtype(&pair, &ty), "`{{T, U}}` is a tuple");
}

/// `fun` is the top of the function axis, every function of every arity, and
/// `function` is the same type, as in Elixir's typespecs.
#[test]
fn fun_and_function_resolve_to_the_function_top() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let fun = resolve(&tel, &mut world, "fun").expect("`fun` is a builtin constructor name");
    let function = resolve(&tel, &mut world, "function").expect("`function` is a builtin constructor name");

    let t = world.types_mut();
    assert_eq!(fun, t.fun_top());
    assert_eq!(function, fun, "`function` is `fun`");
    let unary = {
        let any = t.any();
        t.arrow(&[any], any)
    };
    let binary = {
        let any = t.any();
        t.arrow(&[any, any], any)
    };
    assert!(t.is_subtype(&unary, &fun), "a one-argument function is a function");
    assert!(t.is_subtype(&binary, &fun), "a two-argument function is a function");
}

/// An arrow is the only spelling of a function's signature; `fun` takes no
/// arguments, as `tuple` does.
#[test]
fn applied_fun_reports_the_uniform_arity_error() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "fun(any)").expect_err("nullary `fun` applied should fail");

    assert_eq!(error.msg, "expected 0 type argument(s), got 1 `fun`");
}

/// `{T, U}` is the only fixed-arity spelling; `tuple` takes no arguments, as `map` does.
#[test]
fn applied_tuple_reports_the_uniform_arity_error() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();

    let error = resolve(&tel, &mut world, "tuple(integer, atom)").expect_err("nullary `tuple` applied should fail");

    assert_eq!(error.msg, "expected 0 type argument(s), got 2 `tuple`");
}

/// A spec body as the front door hands it over: its tokens, without the
/// lexer's end-of-input marker.
fn body(tel: &ConfiguredTelemetry, src: &str) -> TypeExprBody {
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("<test>"), src);
    let mut tokens = Lexer::with_source_version_and_name(src, version, "<test>")
        .tokenize(tel)
        .expect("fragment lexes");
    tokens.retain(|token| !matches!(token.tok, Tok::Eof));
    TypeExprBody(tokens)
}

fn spec_when(tel: &ConfiguredTelemetry, params: &[&str], result: &str, constraints: &[(&str, &str)]) -> SpecDecl {
    SpecDecl {
        name: "f".to_string(),
        item: 0,
        param_body_tokens: params.iter().map(|param| body(tel, param)).collect(),
        result_body_tokens: body(tel, result),
        constraints: constraints
            .iter()
            .map(|(var, bound)| (var.to_string(), body(tel, bound)))
            .collect(),
    }
}

/// Elixir's `when a: var` says `a` is a type variable with no bound; only the
/// real bound beside it constrains anything.
#[test]
fn a_var_bound_leaves_its_variable_unconstrained() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let spec = spec_when(&tel, &["a", "b"], "a | b", &[("a", "var"), ("b", "integer")]);

    let resolved = world.resolve_spec(Namespace::default(), &spec).expect("spec resolves");

    let integer = world.types_mut().int();
    let bounds: Vec<Ty> = resolved.constraints.values().copied().collect();
    assert_eq!(bounds, [integer], "only `b: integer` bounds its variable");
}

/// `var` names no type, but its variable still has to be one the spec uses:
/// a misspelled name is reported as it is for any other bound.
#[test]
fn a_var_bound_on_an_unknown_variable_is_refused() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let spec = spec_when(&tel, &["a"], "a", &[("zzz", "var")]);

    let error = world
        .resolve_spec(Namespace::default(), &spec)
        .expect_err("an unused variable's bound is refused");

    assert_eq!(error.msg, "constraint references unknown type variable `zzz`");
}

/// `iodata` is Elixir's `binary | iolist`, and `iolist` nests to any depth.
#[test]
fn iodata_admits_binaries_and_nested_lists_of_bytes_and_binaries() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let iodata = resolve(&tel, &mut world, "iodata").expect("iodata resolves");
    let iolist = resolve(&tel, &mut world, "iolist").expect("iolist resolves");

    for admitted in [
        "binary",
        "[integer]",
        "[binary | integer]",
        "[[[binary]]]",
        "[integer | [binary | [integer]]]",
    ] {
        let ty = resolve(&tel, &mut world, admitted).expect("admitted type resolves");
        assert!(world.types_mut().is_subtype(&ty, &iodata), "iodata admits `{admitted}`");
    }
    for nested in ["[integer]", "[[[binary]]]"] {
        let ty = resolve(&tel, &mut world, nested).expect("nested type resolves");
        assert!(world.types_mut().is_subtype(&ty, &iolist), "iolist admits `{nested}`");
    }
}

#[test]
fn iodata_refuses_what_is_neither_a_binary_nor_a_list_of_bytes_and_binaries() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let iodata = resolve(&tel, &mut world, "iodata").expect("iodata resolves");
    let iolist = resolve(&tel, &mut world, "iolist").expect("iolist resolves");

    for refused in ["atom", "float", "[atom]", "[[float]]", "{binary}"] {
        let ty = resolve(&tel, &mut world, refused).expect("refused type resolves");
        assert!(
            !world.types_mut().is_subtype(&ty, &iodata),
            "iodata refuses `{refused}`"
        );
    }
    let binary = resolve(&tel, &mut world, "binary").expect("binary resolves");
    assert!(
        !world.types_mut().is_subtype(&binary, &iolist),
        "a bare binary is iodata but not an iolist"
    );
}

/// Elixir's lists with a terminator: `maybe_improper_list(e, t)` may be `[]`
/// and ends in `[]` or `t`; `nonempty_maybe_improper_list(e, t)` is that
/// without `[]`; `nonempty_improper_list(e, t)` ends only in `t`.
#[test]
fn terminated_list_names_resolve_to_lists_ending_in_their_terminator() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let maybe = resolve(&tel, &mut world, "maybe_improper_list(integer, atom)").expect("resolves");
    let non_empty_maybe = resolve(&tel, &mut world, "nonempty_maybe_improper_list(integer, atom)").expect("resolves");
    let improper = resolve(&tel, &mut world, "nonempty_improper_list(integer, atom)").expect("resolves");
    let proper = resolve(&tel, &mut world, "[integer]").expect("resolves");
    let empty = resolve(&tel, &mut world, "[]").expect("resolves");

    let t = world.types_mut();
    let int = t.int();
    let atom = t.atom();
    let empty_or_atom = t.union(empty, atom);
    assert_eq!(non_empty_maybe, t.cons(int, empty_or_atom));
    assert_eq!(improper, t.cons(int, atom));
    assert_eq!(maybe, t.union(non_empty_maybe, empty));
    assert!(t.is_subtype(&proper, &maybe), "a proper list may be improper");
    assert!(
        !t.is_subtype(&improper, &proper),
        "an improper list is not a proper one"
    );

    let bare = resolve(&tel, &mut world, "maybe_improper_list()").expect("bare name resolves");
    let any_list = world.types_mut().any_list();
    assert_eq!(bare, any_list, "the bare name is every list");
    assert!(
        resolve(&tel, &mut world, "maybe_improper_list(integer)").is_err(),
        "one argument names neither form"
    );
    assert!(
        resolve(&tel, &mut world, "nonempty_improper_list()").is_err(),
        "Elixir defines nonempty_improper_list only with an element and a terminator"
    );
    assert!(resolve(&tel, &mut world, "nonempty_maybe_improper_list()").is_ok());
}

/// A world that has scoped `source`, with the namespace the module named by
/// `dotted` writes its types in.
fn scoped(source: &str, dotted: &[&str]) -> (World, Namespace) {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let code = world.submit_code(Some("enclosing.fz".to_string()), source.to_string());
    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        fz_engine::DriveOutcome::Resolved
    ));
    assert!(world.demand(super::Job::ScopeCode(code)));
    assert!(matches!(
        super::drive::ExecutionContext::new(&mut world, &tel).drive(),
        fz_engine::DriveOutcome::Resolved
    ));
    let module_named = |world: &mut World, segments: &[&str]| {
        let name =
            crate::modules::identity::ModuleName::from_segments(segments.iter().map(|s| s.to_string()).collect());
        world.reference_module(name)
    };
    // A nested module is scoped when the walk of the module around it reaches it.
    let outermost = module_named(&mut world, &dotted[..1]);
    if world.module_scope(outermost).is_some() {
        assert!(world.demand(super::Job::DefineModule(outermost)));
        assert!(matches!(
            super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            fz_engine::DriveOutcome::Resolved
        ));
    }
    let module = module_named(&mut world, dotted);
    let (_, scope) = world.module_scope(module).expect("the module is scoped");
    (world, scope.namespace())
}

fn resolve_in(world: &mut World, namespace: Namespace, src: &str) -> Ty {
    let tel = ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("<test>"), src);
    let tokens = Lexer::with_source_version_and_name(src, version, "<test>")
        .tokenize(&tel)
        .expect("fragment lexes");
    let expr = parse_type_expr(&tokens).expect("parses");
    world.resolve_type_expr(namespace, &expr).expect("resolves")
}

const BAG: &str = "defmodule Bag do\n  defstruct items: []\nend\n";

/// `%__MODULE__{}` in a type is the struct the type is written in, so it is
/// the same type as the module spelled out.
#[test]
fn a_struct_type_written_with_the_enclosing_module_is_that_modules_struct_type() {
    let (mut world, namespace) = scoped(BAG, &["Bag"]);
    let enclosing = resolve_in(&mut world, namespace, "%__MODULE__{items: [integer]}");
    let spelled = resolve_in(&mut world, namespace, "%Bag{items: [integer]}");
    assert_eq!(enclosing, spelled);
}

/// A nested module's `__MODULE__` is the nested module, not the one around it.
#[test]
fn a_nested_modules_enclosing_module_is_the_nested_module() {
    let source = "defmodule Outer do\n  defstruct a: 1\n  defmodule Inner do\n    defstruct n: 0\n  end\nend\n";
    let (mut world, inner) = scoped(source, &["Outer", "Inner"]);
    let enclosing = resolve_in(&mut world, inner, "%__MODULE__{n: integer}");
    let spelled = resolve_in(&mut world, inner, "%Outer.Inner{n: integer}");
    assert_eq!(enclosing, spelled);
    let outer_struct = resolve_in(&mut world, inner, "%Outer{a: integer}");
    assert_ne!(enclosing, outer_struct);
}

/// `__MODULE__.Inner` is a child of the enclosing module, as in a value.
#[test]
fn the_enclosing_module_names_its_children_in_a_struct_type() {
    let source = "defmodule Outer do\n  defmodule Inner do\n    defstruct n: 0\n  end\nend\n";
    let (mut world, outer) = scoped(source, &["Outer"]);
    let child = resolve_in(&mut world, outer, "%__MODULE__.Inner{n: integer}");
    let spelled = resolve_in(&mut world, outer, "%Outer.Inner{n: integer}");
    assert_eq!(child, spelled);
}

/// A type named through the enclosing module is a type of that module.
#[test]
fn a_remote_type_through_the_enclosing_module_names_a_type_of_that_module() {
    use super::TypeName;
    let (mut world, namespace) = scoped(BAG, &["Bag"]);
    let bag = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec!["Bag".into()]));
    let named = world.reference_type(namespace, &["__MODULE__".to_string(), "t".to_string()], 0);
    assert_eq!(
        named,
        Some(TypeName {
            module: bag,
            name: "t".to_string(),
            arity: 0
        })
    );
}

/// A protocol implementation is its own module, named by protocol and
/// target: that is what `__MODULE__` is inside it.
#[test]
fn an_implementations_enclosing_module_is_the_implementation_module() {
    let source = "defprotocol Sz do\n  def size(x)\nend\ndefmodule Bag do\n  defstruct items: []\nend\n\
                  defimpl Sz, for: Bag do\n  def size(b), do: length(b.items)\nend\n";
    let (mut world, namespace) = scoped(source, &["Sz", "Bag"]);
    let implementation = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Sz".into(),
        "Bag".into(),
    ]));
    let resolved = world.resolve_module_name(
        namespace,
        &crate::modules::identity::ModuleName::from_segments(vec!["__MODULE__".into()]),
    );
    assert_eq!(resolved, implementation);
}
