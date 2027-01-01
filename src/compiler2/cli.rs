//! Compiler2's command-line front door.
//!
//! `fz2` stays narrow on purpose: it submits source text, seeds `main/0`,
//! then drives Compiler2's run/build/interp artifact entry points directly.

use std::ffi::OsString;
use std::fs::read_to_string;
use std::os::unix::ffi::OsStringExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, exit};
use std::time::Duration;

use crate::aot_link;
use crate::diag::diagnostic::Severity;
use crate::diag::driver::emit_through;
use crate::diag::style::ColorMode;
use crate::telemetry::diag_render::{DiagRenderer, DiagnosticStatus};
use crate::telemetry::{ConfiguredTelemetry, JsonlBackend, StatsHandler};
use fz_runtime::counting::Counting;
use fz_runtime::exec_ctx::Argv;

use super::dump::{DumpKind, DumpSpec, FileRequestedOutput, max_requested_stage, parse_dump_spec};
use super::quoted_surface::{MacroCallForm, ScopeForm, ScopeSurface, read_module_body_surface, read_scope_surface};
use super::source_publish::PROGRAM_ENTRY;
use super::{CodeSubmission, Compiler2, ExecutableNeed, RootId, RootSubmission, RunFailure, parse_quoted_program};
use crate::execution_ready::signal_execution_ready;

// Keep the frontdoor drive budget aligned with the slowest fixture path budget;
// larger Enum protocol frontiers can legitimately take more than five seconds
// to close before native/backend blockers are observable.
const FZ2_COMPILER_DRIVE_TIMEOUT: Duration = Duration::from_secs(15);

pub fn run() {
    let CommandLine {
        log_telemetry,
        emit_stats,
        args,
        program_args,
    } = parse_command_line(std::env::args_os().skip(1).collect());

    let tel = ConfiguredTelemetry::new();
    if let Some(path) = log_telemetry.as_deref() {
        let backend = JsonlBackend::new_public_file(Path::new(path)).unwrap_or_else(|error| {
            eprintln!("fz2 --log-telemetry {}: {}", path, error);
            exit(2);
        });
        backend.install(&tel);
    }
    let stats_handler = if emit_stats {
        let stats = StatsHandler::new();
        stats.install(&tel);
        Some(stats)
    } else {
        None
    };
    let diagnostic_status = DiagnosticStatus::new();

    let exit_code = match dispatch(tel, args, program_args, &diagnostic_status) {
        Ok(()) => 0,
        Err(error) => {
            if let Some(message) = error.message.filter(|_| !diagnostic_status.saw_error()) {
                eprintln!("{message}");
            }
            error.code
        }
    };

    if let Some(stats) = stats_handler {
        stats.print_summary();
    }
    if exit_code != 0 {
        exit(exit_code);
    }
}

struct CliError {
    code: i32,
    /// What to print on stderr, if the failure has not already said so.
    message: Option<String>,
}

impl CliError {
    fn usage(message: impl Into<String>) -> Self {
        Self {
            code: 2,
            message: Some(message.into()),
        }
    }

    fn failure(message: impl Into<String>) -> Self {
        Self {
            code: 1,
            message: Some(message.into()),
        }
    }

    fn deferred(message: impl Into<String>) -> Self {
        Self {
            code: 75,
            message: Some(message.into()),
        }
    }

    /// A program run that did not complete. A failed main process has
    /// already printed its failure line, so the command only exits 1; a main
    /// process that exited with a shutdown status exits with it.
    fn run(command: &str, failure: RunFailure) -> Self {
        match failure {
            RunFailure::MainFailed => Self { code: 1, message: None },
            RunFailure::MainExited(status) => Self {
                code: status,
                message: None,
            },
            RunFailure::Error(message) => Self::failure(format!("{command}: {message}")),
        }
    }
}

/// The command line, split once: fz2's own options and command words on one
/// side, the program's arguments on the other.
struct CommandLine {
    log_telemetry: Option<String>,
    emit_stats: bool,
    /// The command, its options and its source path.
    args: Vec<String>,
    /// Every token after the source path of `run` or `interp`, verbatim.
    program_args: Argv,
}

/// The option of a program-running command that consumes the token after it,
/// so that value is never mistaken for the source path.
const DUMP_OPTION: &str = "--dump";
const COUNT_OPTION: &str = "--count";

/// fz fixes where the program's arguments begin: the first token of `run` or
/// `interp` that is neither an option nor an option's value is the source
/// path, and every token after it belongs to the program, `--` included.
/// fz2's global options are read before that point, wherever they sit among
/// the command's own options.
fn parse_command_line(raw_args: Vec<OsString>) -> CommandLine {
    let mut line = CommandLine {
        log_telemetry: None,
        emit_stats: false,
        args: Vec::new(),
        program_args: Argv::default(),
    };
    let mut tokens = raw_args.into_iter();
    while let Some(token) = tokens.next() {
        let text = utf8_option(token);
        match text.as_str() {
            "--log-telemetry" => {
                line.log_telemetry = Some(tokens.next().map(utf8_option).unwrap_or_else(|| {
                    eprintln!("fz2 --log-telemetry expects a path");
                    exit(2);
                }));
            }
            "--emit=stats" => line.emit_stats = true,
            DUMP_OPTION | COUNT_OPTION => {
                line.args.push(text);
                line.args.extend(tokens.next().map(utf8_option));
            }
            _ => {
                let runs_program = matches!(line.args.first().map(String::as_str), Some("run" | "interp"));
                let is_source_path = runs_program && !text.starts_with('-');
                line.args.push(text);
                if is_source_path {
                    line.program_args = Argv::new(tokens.map(OsStringExt::into_vec).collect());
                    break;
                }
            }
        }
    }
    line
}

/// fz2's own options and source paths are text; only the program's arguments
/// are raw bytes.
fn utf8_option(token: OsString) -> String {
    token.into_string().unwrap_or_else(|token| {
        eprintln!("fz2: argument {token:?} is not valid UTF-8");
        exit(2);
    })
}

fn dispatch(
    tel: ConfiguredTelemetry,
    args: Vec<String>,
    program_args: Argv,
    diagnostic_status: &DiagnosticStatus,
) -> Result<(), CliError> {
    // Stress settings fail eagerly, on every run: the lazy thread-local
    // parse fires only when a perturbation site is reached, and a typo'd
    // sweep reading green on the fixtures that never get there is exactly
    // the silent-inert failure the grammar's panic exists to rule out
    // (fz-kdt.141 refutation: 421/584 fixtures completed under a typo).
    super::callsite_dispatch::dispatch_stress::validate_env().map_err(CliError::usage)?;
    match args.first().map(String::as_str) {
        Some("help" | "--help" | "-h") => {
            print_help();
            Ok(())
        }
        Some("run") => run_command(tel, &args[1..], program_args, diagnostic_status),
        Some("interp") => interp_command(tel, &args[1..], program_args, diagnostic_status),
        Some("build") => build_command(tel, &args[1..], diagnostic_status),
        Some("test") => test_command(tel, &args[1..]),
        // Not advertised in `help`: the private per-test entry point `test_command`
        // spawns itself through, one subprocess per discovered test, so a failing
        // `assert` (which aborts the process on the JIT backend) can't take down
        // sibling tests.
        Some("run-test-root") => run_test_root_command(tel, &args[1..], diagnostic_status),
        Some(command) => Err(CliError::usage(format!("fz2: unknown command `{command}`"))),
        None => Err(CliError::usage("fz2 <run|build|interp|test|help> [options] <src.fz>")),
    }
}

fn print_help() {
    print!(
        "\
fz2 — incremental compiler

Usage:
  fz2 <command> [options] <src.fz>
  fz2 run|interp [options] <src.fz> [args...]

Commands:
  run     <src.fz>   JIT-compile and run through Compiler2
  build   <src.fz>   AOT-compile and link through Compiler2 (needs -o)
  interp  <src.fz>   run through Compiler2's backend interpreter
  test    <src.fz>   discover and run every `test(:name) do ... end` in the
                     source (top-level or nested in a `defmodule`), one
                     subprocess per test; add --interp to run each test
                     through the backend interpreter instead of the JIT
  help               show this help (also --help, -h)

Program arguments (run, interp):
  Options go before <src.fz>. Every token after it is the program's, verbatim,
  and System.argv() returns them as binaries. `--` is an ordinary argument. A
  built executable reads its own command line the same way.

Global options (placed before the command):
  --log-telemetry <path>   append JSONL telemetry events to <path>
  --emit=stats             print a stats summary on exit

Compile options (run, build):
  --dump <spec>            install one dump sink; spec is either <path>
                           (kind inferred from extension) or <kind>=<path>

Counting options (run, interp, build, test):
  --count <name>           switch on the counters <name> names; `memory` counts
                           what the program allocates and reuses, `all` every
                           counter. Given more than once, the names add up. A
                           counter that is off reads :disabled, never 0, and a
                           built program counts what it was built with.

build options:
  -o <out>                 output executable path (required)
"
    );
}

fn run_command(
    tel: ConfiguredTelemetry,
    args: &[String],
    program_args: Argv,
    diagnostic_status: &DiagnosticStatus,
) -> Result<(), CliError> {
    let options = parse_source_options("fz2 run [--dump <spec>] [--count <name>] <src.fz> [args...]", args)?;
    let path = options.path;
    let (mut compiler, root) = load_main_root(tel, &path, diagnostic_status)?;
    compiler.set_counting(options.counting);
    compiler.set_program_args(program_args);
    compiler.set_requested_output(Box::new(FileRequestedOutput::new(root, &options.dumps)));
    emit_requested_root_dumps(&mut compiler, root, &options.dumps).map_err(CliError::failure)?;
    compiler
        .run_root_jit(root)
        .map_err(|failure| CliError::run("fz2 run", failure))?;
    Ok(())
}

fn interp_command(
    tel: ConfiguredTelemetry,
    args: &[String],
    program_args: Argv,
    diagnostic_status: &DiagnosticStatus,
) -> Result<(), CliError> {
    let options = parse_source_options("fz2 interp [--dump <spec>] [--count <name>] <src.fz> [args...]", args)?;
    let path = options.path;
    let (mut compiler, root) = load_main_root(tel, &path, diagnostic_status)?;
    compiler.set_counting(options.counting);
    compiler.set_program_args(program_args);
    compiler.set_requested_output(Box::new(FileRequestedOutput::new(root, &options.dumps)));
    emit_requested_root_dumps(&mut compiler, root, &options.dumps).map_err(CliError::failure)?;
    compiler.run_root_interp(root).map_err(|failure| match failure {
        RunFailure::Error(error) if error.contains("not yet supported") => {
            CliError::deferred(format!("fz2 interp: {error}"))
        }
        failure => CliError::run("fz2 interp", failure),
    })?;
    Ok(())
}

fn build_command(
    tel: ConfiguredTelemetry,
    args: &[String],
    diagnostic_status: &DiagnosticStatus,
) -> Result<(), CliError> {
    let mut compiler = configured_compiler(tel, diagnostic_status)?;
    (|| {
        let options = parse_build_options(args)?;
        let path = options.path;
        let output = options.output;
        let root = submit_main_root_from_path(&mut compiler, &path)?;
        compiler.set_counting(options.counting);
        compiler.set_requested_output(Box::new(FileRequestedOutput::new(root, &options.dumps)));
        emit_requested_root_dumps(&mut compiler, root, &options.dumps).map_err(CliError::failure)?;
        let obj_name = path.file_stem().and_then(|stem| stem.to_str()).unwrap_or("fz_program");
        let artifact = compiler
            .compile_root_aot(root, obj_name)
            .map_err(|error| CliError::failure(format!("fz2 build: {error}")))?;
        emit_through(compiler.telemetry(), artifact.diagnostics.as_slice());
        if artifact
            .diagnostics
            .as_slice()
            .iter()
            .any(|diag| diag.severity == Severity::Error)
        {
            return Err(CliError::failure("fz2 build failed with codegen diagnostics"));
        }
        if artifact.main_symbol.is_none() {
            return Err(CliError::failure("fz2 build: no `main/0` function found"));
        }
        aot_link::link_aot_artifact(&artifact, &output, compiler.telemetry())
            .map_err(|error| CliError::failure(format!("fz2 build: {error}")))?;
        Ok(())
    })()
}

/// `fz2 test <src.fz>`: discovers every `test(:name) do ... end` item — at
/// top level or nested in a `defmodule` — and runs each as its own root.
/// Each test runs in a fresh `run-test-root` subprocess, so a test's failure
/// line and exit status are its own and every sibling test still runs.
fn test_command(tel: ConfiguredTelemetry, args: &[String]) -> Result<(), CliError> {
    let options = parse_test_options(args)?;
    let path = options.path;
    let text = read_to_string(&path).map_err(|error| CliError::failure(format!("read {}: {error}", path.display())))?;
    let source_name = absolute_path(&path)?.display().to_string();
    let tests =
        discover_tests(&source_name, &text, &tel).map_err(|error| CliError::failure(format!("fz2 test: {error}")))?;
    let exe = std::env::current_exe().map_err(|error| CliError::failure(format!("fz2 test: {error}")))?;

    println!("Running {}...\n", plural_count(tests.len(), "test", "tests"));
    let mut failures = 0usize;
    for test in &tests {
        let module_arg = test.module_arg();
        let mut command = Command::new(&exe);
        command.arg("run-test-root").arg(&path).arg(&module_arg).arg(&test.name);
        if let Some(flag) = options.backend.flag() {
            command.arg(flag);
        }
        for name in options.counting.names() {
            command.arg(COUNT_OPTION).arg(name);
        }
        let status = command
            .status()
            .map_err(|error| CliError::failure(format!("fz2 test: spawn `run-test-root`: {error}")))?;
        if status.success() {
            println!("  ok  {}", test.display_name());
        } else {
            failures += 1;
            println!("  failed  {}", test.display_name());
        }
    }
    println!(
        "\n{}, {}",
        plural_count(tests.len(), "test", "tests"),
        plural_count(failures, "failure", "failures")
    );
    if failures > 0 {
        return Err(CliError::failure(format!(
            "fz2 test: {failures} of {} tests failed",
            tests.len()
        )));
    }
    Ok(())
}

fn plural_count(count: usize, singular: &str, plural: &str) -> String {
    format!("{count} {}", if count == 1 { singular } else { plural })
}

/// The `test(:name) do ... end` item macro. Not part of the `Kernel` prelude
/// (adding it there would grow the shared bootstrap's reachable-function count
/// for every fz2 program, not just ones that use `test`). `fz2 test` instead
/// registers it as a scoped prelude on the test root's own world — its own
/// `SourceOwner`, scoped in over the runtime prelude — so the user's test file is
/// submitted verbatim with its true on-disk spans intact. It expands to a
/// canonical `def <name>(), do: <body>` AST through the same
/// `Fz.Compiler.define` path every other definition takes.
const TEST_MACRO_PRELUDE_SOURCE: &str = "\
defmacro test(name_atom, [do: body]) do
  source = {:def, [], [{name_atom, [], []}, [{:do, body}]]}
  quote do: Fz.Compiler.define(unquote(source), unquote(__CALLER__))
end
";

/// Source name the test-macro scoped prelude is submitted under. Its own file
/// identity keeps its spans (and any diagnostics it raises) distinct from the
/// user's source, which is submitted verbatim under its own path.
const TEST_MACRO_PRELUDE_NAME: &str = "test:prelude.fz";

/// Private per-test entry point that `test_command` spawns as a subprocess:
/// submits exactly one test function (module-qualified when it lives inside
/// a `defmodule`) as a root and runs it — JIT by default, `--interp` to run it
/// through the backend interpreter instead. The `test` item macro is supplied
/// as a scoped prelude (its own `SourceOwner`), never spliced into the user source,
/// so the user's file keeps its true byte offsets.
fn run_test_root_command(
    tel: ConfiguredTelemetry,
    args: &[String],
    diagnostic_status: &DiagnosticStatus,
) -> Result<(), CliError> {
    let usage = "fz2 run-test-root [--interp|--build] [--count <name>] <src.fz> <module|-> <name>";
    let mut backend = TestBackend::Jit;
    let mut counting = Counting::NONE;
    let mut positional = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            flag if TestBackend::from_flag(flag).is_some() => backend = TestBackend::from_flag(flag).unwrap(),
            COUNT_OPTION => counting = counting.with(parse_count_name(usage, args.next())?),
            other => positional.push(other),
        }
    }
    let [path, module_arg, name] = positional[..] else {
        return Err(CliError::usage(usage));
    };
    let module_name = (module_arg != "-").then(|| module_arg.to_string());
    let path = Path::new(path);
    let source_name = absolute_path(path)?.display().to_string();
    let text = read_to_string(path).map_err(|error| CliError::failure(format!("read {}: {error}", path.display())))?;
    let (mut compiler, root) = load_test_root_from_text(
        tel,
        source_name,
        text,
        module_name,
        name.to_string(),
        0,
        diagnostic_status,
    )?;
    compiler.set_counting(counting);
    match backend {
        TestBackend::Interp => compiler
            .run_root_interp(root)
            .map(drop)
            .map_err(|failure| CliError::run("fz2 test", failure)),
        TestBackend::Jit => compiler
            .run_root_jit(root)
            .map(drop)
            .map_err(|failure| CliError::run("fz2 test", failure)),
        TestBackend::Build => build_and_run_test_root(&mut compiler, root, name),
    }
}

/// Builds one test root into a binary under the system temp directory and runs
/// it: the binary's own stdout, stderr and exit status are the test's.
fn build_and_run_test_root(
    compiler: &mut Compiler2<ConfiguredTelemetry>,
    root: RootId,
    name: &str,
) -> Result<(), CliError> {
    let artifact = compiler
        .compile_root_aot(root, name)
        .map_err(|error| CliError::failure(format!("fz2 test: {error}")))?;
    emit_through(compiler.telemetry(), artifact.diagnostics.as_slice());
    if artifact
        .diagnostics
        .as_slice()
        .iter()
        .any(|diag| diag.severity == Severity::Error)
    {
        return Err(CliError::failure("fz2 test: build failed with codegen diagnostics"));
    }
    let binary = TempBinary(std::env::temp_dir().join(format!("fz2_test_{}_{name}", std::process::id())));
    aot_link::link_aot_artifact(&artifact, &binary.0, compiler.telemetry())
        .map_err(|error| CliError::failure(format!("fz2 test: {error}")))?;
    signal_execution_ready(compiler.telemetry());
    let mut child = Command::new(&binary.0)
        .spawn()
        .map_err(|error| CliError::failure(format!("fz2 test: run {}: {error}", binary.0.display())))?;
    // The system checks a running image's signature by its pathname, so the
    // file stays until the root has exited.
    let status = child
        .wait()
        .map_err(|error| CliError::failure(format!("fz2 test: wait for {name}: {error}")))?;
    match status.code() {
        Some(0) => Ok(()),
        Some(code) => Err(CliError::run("fz2 test", RunFailure::MainExited(code))),
        None => Err(CliError::failure(format!("fz2 test: {name} was killed ({status})"))),
    }
}

/// A built test binary's file, removed when this owner is dropped.
struct TempBinary(PathBuf);

impl Drop for TempBinary {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Which backend runs each discovered test.
#[derive(Clone, Copy)]
enum TestBackend {
    Jit,
    Interp,
    /// Ahead of time: the test root is built into a binary and that binary is run.
    Build,
}

impl TestBackend {
    /// The flag that selects this backend on `fz2 test` and `run-test-root`.
    fn flag(self) -> Option<&'static str> {
        match self {
            TestBackend::Jit => None,
            TestBackend::Interp => Some("--interp"),
            TestBackend::Build => Some("--build"),
        }
    }

    fn from_flag(flag: &str) -> Option<TestBackend> {
        [TestBackend::Interp, TestBackend::Build]
            .into_iter()
            .find(|backend| backend.flag() == Some(flag))
    }
}

struct TestOptions {
    path: PathBuf,
    backend: TestBackend,
    counting: Counting,
}

fn parse_test_options(args: &[String]) -> Result<TestOptions, CliError> {
    let usage = "fz2 test [--interp|--build] [--count <name>] <src.fz>";
    let mut path = None;
    let mut backend = TestBackend::Jit;
    let mut counting = Counting::NONE;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            flag if TestBackend::from_flag(flag).is_some() => backend = TestBackend::from_flag(flag).unwrap(),
            COUNT_OPTION => counting = counting.with(parse_count_name(usage, args.next())?),
            other if !other.starts_with('-') && path.is_none() => path = Some(PathBuf::from(other)),
            other => return Err(CliError::usage(format!("{usage}\nunknown arg `{other}`"))),
        }
    }
    let path = path.ok_or_else(|| CliError::usage(usage))?;
    Ok(TestOptions {
        path,
        backend,
        counting,
    })
}

/// One discovered `test(:name) do ... end` item, qualified by the
/// `defmodule` path it is nested in (empty for a top-level test).
struct DiscoveredTest {
    module_path: Vec<String>,
    name: String,
}

impl DiscoveredTest {
    fn display_name(&self) -> String {
        if self.module_path.is_empty() {
            self.name.clone()
        } else {
            format!("{}.{}", self.module_path.join("."), self.name)
        }
    }

    /// The `submit_root` module name (`.`-joined), or `-` when the test is
    /// top-level — the sentinel `run-test-root` decodes back to `None`.
    fn module_arg(&self) -> String {
        if self.module_path.is_empty() {
            "-".to_string()
        } else {
            self.module_path.join(".")
        }
    }
}

/// Reads the source's top-level surface (and every nested `defmodule` body)
/// to find `test(:name) do ... end` items, without running any semantic
/// compilation. `test` is an ordinary `defmacro` (from the `Kernel` prelude)
/// expanding to a plain `fn`, so at this pre-expansion read it is just an
/// item-position macro call named `test` whose first argument is the atom
/// naming the fn it will define; real compilation (via `load_root`) expands
/// and defines it exactly as any other item macro would.
fn discover_tests(source_name: &str, text: &str, tel: &ConfiguredTelemetry) -> Result<Vec<DiscoveredTest>, String> {
    let mut source_map = crate::source::SourceMap::default();
    let source_version = source_map.add_code(Some(source_name), text);
    let quoted_root = parse_quoted_program(&source_map, source_version, tel).map_err(|error| format!("{error}"))?;
    let surface = read_scope_surface(&quoted_root, &source_map).map_err(|error| format!("{error}"))?;
    let mut module_path = Vec::new();
    let mut tests = Vec::new();
    collect_tests(&surface, &mut module_path, &mut tests, &source_map)?;
    tests.sort_by_key(DiscoveredTest::display_name);
    Ok(tests)
}

fn collect_tests(
    surface: &ScopeSurface,
    module_path: &mut Vec<String>,
    out: &mut Vec<DiscoveredTest>,
    sources: &crate::source::SourceMap,
) -> Result<(), String> {
    for form in &surface.forms {
        match form {
            // A pre-expansion user read never yields `ScopeForm::Module`
            // (`defmodule` is itself just an item-position macro call, per
            // `quoted_surface::build_form`) but handle it defensively in case
            // a future canonicalized read ever lands here.
            ScopeForm::Module(module) => {
                let parent_len = module_path.len();
                module_path.extend_from_slice(module.name.segments());
                let nested_result = read_module_body_surface(module, sources)
                    .map_err(|error| format!("{error}"))
                    .and_then(|nested| collect_tests(&nested, module_path, out, sources));
                module_path.truncate(parent_len);
                nested_result?;
            }
            ScopeForm::MacroCall(macro_call) => {
                collect_from_macro_call(macro_call, module_path, out, sources)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// A pre-expansion item-position call is one of: `test(<atom>, ...)`
/// (recorded as a discovered test), `defmodule <alias> do ... end` (recursed
/// into with the alias pushed onto `module_path`), or anything else (a
/// user-defined macro, `defprotocol`, etc. — not test-shaped, skipped).
fn collect_from_macro_call(
    macro_call: &MacroCallForm,
    module_path: &mut Vec<String>,
    out: &mut Vec<DiscoveredTest>,
    sources: &crate::source::SourceMap,
) -> Result<(), String> {
    let cursor = macro_call.source.cursor();
    let Some(node) = cursor.ast_node(sources).map_err(|error| error.to_string())? else {
        return Ok(());
    };
    if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
        return Ok(());
    }
    let head = node.head.atom_name().map_err(|error| error.to_string())?;
    match head.as_str() {
        "test" => {
            // Only a `test(<atom>, [do: ...])` shape is a test the macro can
            // expand. A non-atom name (`test("x") do ... end`) or a second
            // argument that is not a `do`-keyword list (`test(:t, 42)`) is not
            // this macro's shape, so it is skipped here rather than discovered
            // and left to blow up opaquely inside macro expansion.
            let args = node.tail.list_items().map_err(|error| error.to_string())?;
            let name = match args.first() {
                Some(first) if first.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM => {
                    Some(first.atom_name().map_err(|error| error.to_string())?.to_string())
                }
                _ => None,
            };
            // A second argument that is not a `do`-keyword list (e.g. a bare
            // int) simply is not a do-body, so a read error here means "not a
            // test", not a hard failure.
            let has_do_body = args
                .get(1)
                .and_then(|kwargs| do_keyword_body_root(&macro_call.source, kwargs).ok().flatten())
                .is_some();
            if let (Some(name), true) = (name, args.len() == 2 && has_do_body) {
                out.push(DiscoveredTest {
                    module_path: module_path.clone(),
                    name,
                });
            }
            Ok(())
        }
        "defmodule" => {
            let args = node.tail.list_items().map_err(|error| error.to_string())?;
            let Some(alias) = args.first() else {
                return Ok(());
            };
            let Some(kwargs) = args.get(1) else {
                return Ok(());
            };
            let module_name = module_alias_name(alias, sources).map_err(|error| error.to_string())?;
            let Some(module_name) = module_name else {
                return Ok(());
            };
            let body_root = do_keyword_body_root(&macro_call.source, kwargs).map_err(|error| error.to_string())?;
            let Some(body_root) = body_root else {
                return Ok(());
            };
            let nested = read_scope_surface(&body_root, sources).map_err(|error| format!("{error}"))?;
            module_path.push(module_name);
            let result = collect_tests(&nested, module_path, out, sources);
            module_path.pop();
            result
        }
        _ => Ok(()),
    }
}

/// Reads a quoted `__aliases__` node (e.g. `MathTest`, `A.B`) into its
/// dotted name. `None` (rather than an error) for anything that isn't an
/// alias — a `defmodule` head this malformed will fail properly at real
/// compile time; discovery just skips it.
fn module_alias_name(
    cursor: &super::source::QuotedSourceCursor,
    sources: &crate::source::SourceMap,
) -> Result<Option<String>, super::source::QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(None);
    };
    if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM
        || node.head.atom_name()? != "__aliases__"
    {
        return Ok(None);
    }
    Ok(Some(node.tail.list_atom_names()?.join(".")))
}

/// Given a call's trailing keyword-list argument, returns the `:do` entry's
/// value root (the module or function body), or `None` if there is no `do:` entry.
fn do_keyword_body_root(
    owner: &super::source::QuotedSourceRoot,
    kwargs: &super::source::QuotedSourceCursor,
) -> Result<Option<super::source::QuotedSourceRoot>, super::source::QuotedSourceError> {
    for entry in kwargs.list_items()? {
        let tuple = entry.tuple_items()?;
        if tuple.len() == 2 && tuple[0].atom_name()? == "do" {
            return Ok(Some(owner.subroot(tuple[1].root())));
        }
    }
    Ok(None)
}

struct SourceOptions {
    path: PathBuf,
    dumps: Vec<DumpSpec>,
    counting: Counting,
}

struct BuildOptions {
    path: PathBuf,
    output: PathBuf,
    dumps: Vec<DumpSpec>,
    counting: Counting,
}

/// What the name after `--count` switches on.
fn parse_count_name(usage: &str, name: Option<&String>) -> Result<Counting, CliError> {
    let name = name.ok_or_else(|| {
        CliError::usage(format!(
            "{usage}
{COUNT_OPTION} expects a counter name"
        ))
    })?;
    Counting::named(name).map_err(|error| {
        CliError::usage(format!(
            "{usage}
{error}"
        ))
    })
}

/// Options up to the source path, which ends them: whatever follows the path
/// is the program's and never reaches here (see `parse_command_line`).
fn parse_source_options(usage: &'static str, args: &[String]) -> Result<SourceOptions, CliError> {
    let mut dumps = Vec::new();
    let mut counting = Counting::NONE;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--dump" => {
                index += 1;
                let spec = args
                    .get(index)
                    .ok_or_else(|| CliError::usage(format!("{usage}\n--dump expects a spec")))?;
                dumps.push(parse_dump_spec(spec).map_err(CliError::usage)?);
            }
            COUNT_OPTION => {
                index += 1;
                counting = counting.with(parse_count_name(usage, args.get(index))?);
            }
            other if other.starts_with('-') => {
                return Err(CliError::usage(format!("{usage}\nunknown arg `{other}`")));
            }
            path => {
                return Ok(SourceOptions {
                    path: PathBuf::from(path),
                    dumps,
                    counting,
                });
            }
        }
        index += 1;
    }
    Err(CliError::usage(usage))
}

const BUILD_USAGE: &str = "fz2 build [--dump <spec>] [--count <name>] <src.fz> -o <out>";

fn parse_build_options(args: &[String]) -> Result<BuildOptions, CliError> {
    let mut path = None;
    let mut output = None;
    let mut dumps = Vec::new();
    let mut counting = Counting::NONE;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--dump" => {
                index += 1;
                let spec = args
                    .get(index)
                    .ok_or_else(|| CliError::usage(format!("{BUILD_USAGE}\n--dump expects a spec")))?;
                dumps.push(parse_dump_spec(spec).map_err(CliError::usage)?);
            }
            COUNT_OPTION => {
                index += 1;
                counting = counting.with(parse_count_name(BUILD_USAGE, args.get(index))?);
            }
            "-o" => {
                index += 1;
                output = Some(PathBuf::from(
                    args.get(index).cloned().ok_or_else(|| CliError::usage(BUILD_USAGE))?,
                ));
            }
            other if !other.starts_with('-') && path.is_none() => path = Some(PathBuf::from(other)),
            other => {
                return Err(CliError::usage(format!("{BUILD_USAGE}\nunknown arg `{other}`")));
            }
        }
        index += 1;
    }
    let path = path.ok_or_else(|| CliError::usage(BUILD_USAGE))?;
    let output = output.ok_or_else(|| CliError::usage("fz2 build: -o <out> is required"))?;
    Ok(BuildOptions {
        path,
        output,
        dumps,
        counting,
    })
}

fn emit_requested_root_dumps(
    compiler: &mut Compiler2<ConfiguredTelemetry>,
    root: RootId,
    dumps: &[DumpSpec],
) -> Result<(), String> {
    if let Some(stage) = max_requested_stage(dumps) {
        let (backend, native) = compiler
            .drive_root_to_dump_stage(root, stage)
            .map_err(|error| format!("fz2 dump prep: {error}"))?;
        compiler.emit_requested_program_dumps(root, &backend, native.as_deref());
    }
    // The types/activations dumps are served from the product-path activation
    // inventory, independently of any backend/native stage drive above, so they
    // never depend on a root-wide semantic inventory.
    if dumps
        .iter()
        .any(|spec| matches!(spec.kind, DumpKind::Types | DumpKind::Activations))
    {
        compiler
            .emit_product_semantic_dumps(root)
            .map_err(|error| format!("fz2 dump prep: {error}"))?;
    }
    Ok(())
}

fn load_main_root(
    tel: ConfiguredTelemetry,
    path: &Path,
    diagnostic_status: &DiagnosticStatus,
) -> Result<(Compiler2<ConfiguredTelemetry>, RootId), CliError> {
    load_root(tel, path, None, PROGRAM_ENTRY.to_string(), 0, diagnostic_status)
}

fn load_root(
    tel: ConfiguredTelemetry,
    path: &Path,
    module_name: Option<String>,
    name: String,
    arity: usize,
    diagnostic_status: &DiagnosticStatus,
) -> Result<(Compiler2<ConfiguredTelemetry>, RootId), CliError> {
    let mut compiler = configured_compiler(tel, diagnostic_status)?;
    let root = submit_root_from_path(&mut compiler, path, module_name, name, arity)?;
    Ok((compiler, root))
}

fn configured_compiler(
    tel: ConfiguredTelemetry,
    diagnostic_status: &DiagnosticStatus,
) -> Result<Compiler2<ConfiguredTelemetry>, CliError> {
    let mut compiler = Compiler2::new(tel);
    compiler
        .source_map()
        .borrow_mut()
        .set_working_directory(working_directory()?);
    DiagRenderer::new_to_stderr_with_status(
        compiler.source_map(),
        diagnostic_color_mode(),
        diagnostic_status.clone(),
    )
    .install(compiler.telemetry());
    compiler.set_drive_timeout(FZ2_COMPILER_DRIVE_TIMEOUT);
    Ok(compiler)
}

/// `path` from the root, with its `.` and `..` resolved by name alone, as
/// Elixir's `Path.expand/1` does: the name of the source it holds.
fn absolute_path(path: &Path) -> Result<PathBuf, CliError> {
    let mut absolute = PathBuf::new();
    for component in working_directory()?.join(path).components() {
        match component {
            Component::ParentDir => {
                absolute.pop();
            }
            Component::CurDir => {}
            named => absolute.push(named),
        }
    }
    Ok(absolute)
}

fn working_directory() -> Result<PathBuf, CliError> {
    std::env::current_dir().map_err(|error| CliError::failure(format!("read the working directory: {error}")))
}

fn submit_main_root_from_path(compiler: &mut Compiler2<ConfiguredTelemetry>, path: &Path) -> Result<RootId, CliError> {
    submit_root_from_path(compiler, path, None, PROGRAM_ENTRY.to_string(), 0)
}

fn submit_root_from_path(
    compiler: &mut Compiler2<ConfiguredTelemetry>,
    path: &Path,
    module_name: Option<String>,
    name: String,
    arity: usize,
) -> Result<RootId, CliError> {
    let source_name = absolute_path(path)?.display().to_string();
    let text = read_to_string(path).map_err(|error| CliError::failure(format!("read {}: {error}", path.display())))?;
    Ok(submit_root_from_text(
        compiler,
        source_name,
        text,
        module_name,
        name,
        arity,
    ))
}

fn submit_root_from_text(
    compiler: &mut Compiler2<ConfiguredTelemetry>,
    source_name: String,
    text: String,
    module_name: Option<String>,
    name: String,
    arity: usize,
) -> RootId {
    compiler.submit_code(CodeSubmission {
        name: Some(source_name),
        text,
    });
    compiler.submit_root(RootSubmission {
        module_name,
        name,
        arity,
        need: ExecutableNeed::Value,
    })
}

/// Like ordinary root setup but first registers the `test` item macro as a
/// scoped prelude, so the submitted test source — passed verbatim, spans
/// intact — can use `test(:name) do ... end` without the macro being spliced
/// into its text or added to the global Kernel bootstrap.
fn load_test_root_from_text(
    tel: ConfiguredTelemetry,
    source_name: String,
    text: String,
    module_name: Option<String>,
    name: String,
    arity: usize,
    diagnostic_status: &DiagnosticStatus,
) -> Result<(Compiler2<ConfiguredTelemetry>, RootId), CliError> {
    let mut compiler = configured_compiler(tel, diagnostic_status)?;
    compiler.submit_scoped_prelude(CodeSubmission {
        name: Some(TEST_MACRO_PRELUDE_NAME.to_string()),
        text: TEST_MACRO_PRELUDE_SOURCE.to_string(),
    });
    compiler.submit_code(CodeSubmission {
        name: Some(source_name),
        text,
    });
    let root = compiler.submit_root(RootSubmission {
        module_name,
        name,
        arity,
        need: ExecutableNeed::Value,
    });
    Ok((compiler, root))
}

fn diagnostic_color_mode() -> ColorMode {
    if std::env::var_os("NO_COLOR").is_some() {
        ColorMode::Never
    } else {
        ColorMode::Auto
    }
}

#[cfg(test)]
#[path = "cli_test.rs"]
mod cli_test;
