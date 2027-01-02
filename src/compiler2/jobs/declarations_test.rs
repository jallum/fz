use crate::compiler2::{CodeSubmission, Compiler2, FactKey, Job};
use crate::modules::identity::ModuleName;
use crate::modules::runtime_library;
use crate::telemetry::{Capture, ConfiguredTelemetry};

/// The library's declarations are not checked on each compile; a program
/// would pay for hundreds of contracts it never uses. They are checked here
/// instead, once, so a typo in a library `@spec`, `@type` or extern fails
/// the gate rather than going unnoticed until something calls it.
#[test]
fn every_library_declaration_is_checked() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    let owners = runtime_library::module_sources()
        .map(|(name, _)| {
            let world = compiler.world_mut();
            let module = world.reference_module(ModuleName::parse_dotted(name).expect("library module name"));
            let owner = world
                .ensure_runtime_module(module)
                .expect("a library module has a source");
            compiler.demand(Job::CheckDeclarations(owner));
            (name, owner)
        })
        .collect::<Vec<_>>();
    compiler.drive();

    let reports = capture
        .events()
        .iter()
        .filter_map(|event| event.diagnostic.as_ref())
        .map(|diagnostic| diagnostic.message.clone())
        .collect::<Vec<_>>();
    assert_eq!(reports, Vec::<String>::new(), "every library declaration resolves");
    let unchecked = owners
        .iter()
        .filter(|(_, owner)| !compiler.world().has_fact(&FactKey::DeclarationsChecked(*owner)))
        .map(|(name, _)| *name)
        .collect::<Vec<_>>();
    assert_eq!(unchecked, Vec::<&str>::new(), "every library module is checked");
}

/// What `source`'s declarations report when they are checked, as
/// `(code, message)`, and whether the check finished.
fn declaration_reports(source: &str) -> (Vec<(String, String)>, bool) {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    let owner = compiler.submit_code(CodeSubmission {
        name: Some("callbacks.fz".to_string()),
        text: source.to_string(),
    });
    compiler.demand(Job::CheckDeclarations(owner));
    compiler.drive();
    let reports = capture
        .events()
        .iter()
        .filter_map(|event| event.diagnostic.as_ref())
        .map(|diagnostic| (diagnostic.code.0.to_string(), diagnostic.message.clone()))
        .collect();
    (reports, compiler.world().has_fact(&FactKey::DeclarationsChecked(owner)))
}

#[test]
fn a_callback_naming_a_type_nothing_declares_is_refused_under_the_name() {
    for callback in [
        "@callback run(nope) :: integer",
        "@callback run(integer) :: nope",
        "@macrocallback run(integer) :: nope",
        "@callback run(a) :: a when a: nope",
    ] {
        let (reports, _) = declaration_reports(&format!("defmodule Beh do\n  {callback}\nend\n"));
        assert_eq!(
            reports,
            vec![("resolve/type-alias".to_string(), "unknown type name `nope`".to_string())],
            "{callback}",
        );
    }
}

/// Nothing uses the type, and its struct may be defined above or below it.
#[test]
fn a_type_naming_a_field_its_struct_lacks_is_refused_wherever_the_struct_is_defined() {
    let point = "defmodule Point do\n  defstruct [:x, :y]\nend\n";
    let named = "defmodule Q do\n  @type t :: %Point{x: integer, bogus: integer}\nend\n";
    for source in [format!("{point}{named}"), format!("{named}{point}")] {
        let (reports, _) = declaration_reports(&source);
        assert_eq!(
            reports,
            vec![(
                "resolve/unknown-struct-field".to_string(),
                "struct `Point` has no field `bogus`".to_string()
            )],
            "{source}",
        );
    }
}

#[test]
fn a_callback_outside_any_module_is_checked_too() {
    let (reports, _) = declaration_reports("@callback run(nope) :: integer\n");
    assert_eq!(
        reports,
        vec![("resolve/type-alias".to_string(), "unknown type name `nope`".to_string())],
    );
}

#[test]
fn a_callback_naming_a_field_its_struct_lacks_is_refused_under_the_field() {
    let source = "defmodule Beh do\n  defstruct a: 1\n  @callback run(%__MODULE__{zz: integer}) :: integer\nend\n";
    let (reports, _) = declaration_reports(source);
    assert_eq!(
        reports,
        vec![(
            "resolve/unknown-struct-field".to_string(),
            "struct `Beh` has no field `zz`".to_string()
        )],
    );
}

#[test]
fn a_callback_reads_the_types_a_spec_reads_and_the_check_finishes() {
    let source = concat!(
        "defmodule Beh do\n",
        "  defstruct n: 0\n",
        "  @callback plain(integer) :: integer\n",
        "  @callback listed([item]) :: {:ok, item} | :error\n",
        "  @callback again(item, item) :: item\n",
        "  @callback label(String.t()) :: String.t()\n",
        "  @callback mapper((integer -> integer), [integer]) :: [integer]\n",
        "  @callback bounded(a) :: a when a: integer\n",
        "  @callback shaped(%__MODULE__{}) :: %__MODULE__{n: integer}\n",
        "  @callback later(after_it) :: after_it\n",
        "  @macrocallback expand(integer) :: integer\n",
        "  @optional_callbacks plain: 1\n",
        "  @type item :: atom\n",
        "  @type after_it :: integer\n",
        "end\n",
    );
    let (reports, checked) = declaration_reports(source);
    assert_eq!(reports, Vec::<(String, String)>::new(), "every callback resolves");
    assert!(
        checked,
        "the check waits on each type a callback names once, and finishes"
    );
}
