use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::telemetry::ConfiguredTelemetry;
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};

/// The runtime functions an AOT program's C `main` calls, in the order its
/// code calls them.
fn c_main_calls(source: &str) -> Vec<String> {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("aot_main_test.fz".to_string()),
        text: source.to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let artifact = compiler
        .compile_root_aot(root, "aot_main_test")
        .expect("compile the program");
    let object = object::File::parse(artifact.object.as_slice()).expect("parse the emitted object");
    let unmangled = |name: &str| name.strip_prefix('_').unwrap_or(name).to_string();
    let main = object
        .symbols()
        .find(|symbol| symbol.name().is_ok_and(|name| unmangled(name) == "main"))
        .expect("the object defines main");
    let section = object
        .section_by_index(main.section_index().expect("main lies in a section"))
        .expect("main's section");
    let main_start = main.address() - section.address();
    let mut calls: Vec<(u64, String)> = section
        .relocations()
        .filter(|(offset, _)| *offset >= main_start)
        .filter_map(|(offset, relocation)| match relocation.target() {
            RelocationTarget::Symbol(index) => {
                let symbol = object.symbol_by_index(index).ok()?;
                let name = symbol.name().ok()?;
                symbol.is_undefined().then(|| (offset, unmangled(name)))
            }
            _ => None,
        })
        .collect();
    calls.sort();
    calls.into_iter().map(|(_, name)| name).collect()
}

/// Intent: an AOT program compares its baked layout with its runtime's before
/// it calls anything else in the runtime, so no runtime code runs against a
/// runtime laid out differently.
#[test]
fn an_aot_programs_first_runtime_call_checks_the_runtimes_layout() {
    let calls = c_main_calls("def main(), do: 0\n");

    assert_eq!(
        calls.first().map(String::as_str),
        Some("fz_aot_check_layout"),
        "main's runtime calls, in order: {calls:?}"
    );
    assert!(
        calls.iter().any(|call| call == "fz_aot_setup"),
        "main still sets the program up: {calls:?}"
    );
}
