use std::collections::{BTreeMap, BTreeSet};
use std::env::temp_dir;
use std::ffi::{OsStr, OsString};
use std::fs::{metadata, read, read_to_string, write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
mod support;
use support::ScratchPath;

use fz::causal::{CausalReport, FormulaWork, parse_public_trace};

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TargetFixture {
    source: &'static str,
    golden: &'static str,
    runtime_demand_walks: u64,
    mainline_runtime_demand_walks: u64,
    mainline_runtime_demand_door: ObservationDoor,
}

// The walk counts are how many times `DeriveRuntimeDemand` actually walks a
// body for these three fixtures: `runtime_demand_walks` under the cold
// compile the target report measures, `mainline_runtime_demand_walks` under
// the whole mainline run behind the named door. They are the work-is-
// proportional-to-input signal, so they are pinned exactly and a move in
// either direction is a finding.
//
// What sets them: `Enum.to_list/1` reaches a list through a clause typed
// `[a]` rather than reducing and reversing it back, the comparison operators
// widen a mixed numeric pair inside a typed clause rather than through an
// inlined coercion, complete capture retention makes the predicate fixture's
// late edges exact, and tuple-field demands join as prefixes so a field one
// consumer reads stays distinct from a field another ignores instead of
// coarsening the pair to `whole`, and `inspect` answers `utf8`, so the
// fixtures that render a value are specialised on that known result. A run missing a callee's answer waits for
// it rather than concluding on a guess that a later run has to revise. A
// dispatch join merges rows that differ in one input, so a clause reached as
// `map` and as every other term is one activation, not two.
const TARGET_FIXTURES: [TargetFixture; 3] = [
    TargetFixture {
        source: "fixtures/00420_enum_take_drop_split.fz",
        golden: "fixtures/00420_enum_take_drop_split.fz",
        runtime_demand_walks: 619,
        mainline_runtime_demand_walks: 6252,
        mainline_runtime_demand_door: ObservationDoor::Interp,
    },
    TargetFixture {
        source: "fixtures/00571_enum_predicate_search.fz",
        golden: "fixtures/00571_enum_predicate_search.fz",
        runtime_demand_walks: 604,
        mainline_runtime_demand_walks: 6378,
        mainline_runtime_demand_door: ObservationDoor::Interp,
    },
    TargetFixture {
        source: "fixtures/00567_fz_f98_range_map_converges.fz",
        golden: "fixtures/00567_fz_f98_range_map_converges.fz",
        runtime_demand_walks: 128,
        mainline_runtime_demand_walks: 2971,
        mainline_runtime_demand_door: ObservationDoor::Run,
    },
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObservationDoor {
    Interp,
    Run,
}

impl ObservationDoor {
    const fn name(self) -> &'static str {
        match self {
            Self::Interp => "interp",
            Self::Run => "run",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObservationTelemetry {
    PublicJsonl,
}

impl ObservationTelemetry {
    const fn name(self) -> &'static str {
        match self {
            Self::PublicJsonl => "public-jsonl",
        }
    }

    fn append_args(self, path: &Path, args: &mut Vec<OsString>) {
        match self {
            Self::PublicJsonl => {
                args.push("--log-telemetry".into());
                args.push(path.into());
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObservationDump {
    Backend,
    Native,
}

impl ObservationDump {
    const fn name(self) -> &'static str {
        match self {
            Self::Backend => "backend",
            Self::Native => "native",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ObservationEnvironment {
    inherited: bool,
    fixed_overrides: &'static [(&'static str, &'static str)],
}

impl std::fmt::Display for ObservationEnvironment {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(if self.inherited { "inherited" } else { "fixed" })?;
        for (name, value) in self.fixed_overrides {
            write!(formatter, "+{name}={value}")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ObservationSpec {
    door: ObservationDoor,
    telemetry: ObservationTelemetry,
    dump: ObservationDump,
    environment: ObservationEnvironment,
}

const TARGET_OBSERVATION_SPEC: ObservationSpec = ObservationSpec {
    door: ObservationDoor::Interp,
    telemetry: ObservationTelemetry::PublicJsonl,
    dump: ObservationDump::Backend,
    environment: ObservationEnvironment {
        inherited: true,
        fixed_overrides: &[],
    },
};

impl ObservationSpec {
    fn invocation(self, fixture: TargetFixture, trace: &Path, dump: &Path) -> ObservationInvocation {
        let mut args = Vec::with_capacity(6);
        self.telemetry.append_args(trace, &mut args);
        args.push(self.door.name().into());
        args.push("--dump".into());
        args.push(format!("{}={}", self.dump.name(), dump.display()).into());
        args.push(fixture.source.into());
        ObservationInvocation {
            args,
            environment: self.environment,
        }
    }
}

impl std::fmt::Display for ObservationSpec {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "door={} telemetry={} dump={} env={}",
            self.door.name(),
            self.telemetry.name(),
            self.dump.name(),
            self.environment,
        )
    }
}

#[derive(Debug, PartialEq, Eq)]
struct ObservationInvocation {
    args: Vec<OsString>,
    environment: ObservationEnvironment,
}

impl ObservationInvocation {
    fn command(&self) -> Command {
        self.configure(Command::new(FZ2_BIN))
    }

    fn configure(&self, mut command: Command) -> Command {
        if !self.environment.inherited {
            command.env_clear();
        }
        command.envs(self.environment.fixed_overrides.iter().copied());
        command.args(&self.args);
        command
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObservationProcess {
    First,
    Second,
}

impl ObservationProcess {
    const ALL: [Self; 2] = [Self::First, Self::Second];

    const fn phase(self) -> &'static str {
        match self {
            Self::First => "first-process",
            Self::Second => "second-process",
        }
    }
}

fn sum_reporting_counts(counts: impl IntoIterator<Item = (String, u64)>) -> BTreeMap<String, u64> {
    counts.into_iter().fold(BTreeMap::new(), |mut sums, (identity, count)| {
        *sums.entry(identity).or_default() += count;
        sums
    })
}

fn run_fz2(args: &[&OsStr]) -> Output {
    Command::new(FZ2_BIN).args(args).output().expect("invoke fz2 binary")
}

#[derive(Debug)]
struct ObservationFailure {
    spec: ObservationSpec,
    fixture: &'static str,
    phase: &'static str,
    ratchet: &'static str,
    detail: String,
}

impl std::fmt::Display for ObservationFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "fixture={} {} phase={} ratchet={}: {}",
            self.fixture, self.spec, self.phase, self.ratchet, self.detail,
        )
    }
}

impl std::error::Error for ObservationFailure {}

fn observation_failure(
    spec: ObservationSpec,
    fixture: TargetFixture,
    phase: &'static str,
    ratchet: &'static str,
    detail: impl Into<String>,
) -> ObservationFailure {
    ObservationFailure {
        spec,
        fixture: fixture.source,
        phase,
        ratchet,
        detail: detail.into(),
    }
}

/// What an observation file holds; the file goes when `file` is dropped.
fn read_observation(file: ScratchPath, request: ProcessRequest, artifact: &str) -> Result<Vec<u8>, ObservationFailure> {
    std::fs::read(&file).map_err(|cause| {
        observation_failure(
            request.spec,
            request.fixture,
            request.process.phase(),
            "observation-production",
            format!("read {artifact} {}: {cause}", file.display()),
        )
    })
}

#[derive(Clone)]
struct ProcessObservation {
    stdout: String,
    stderr: Vec<u8>,
    report: CausalReport,
    backend: String,
}

struct TargetObservation<T = ProcessObservation> {
    spec: ObservationSpec,
    fixture: TargetFixture,
    processes: [T; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProcessRequest {
    spec: ObservationSpec,
    fixture: TargetFixture,
    process: ObservationProcess,
}

fn produce_target_observations<T, E>(
    spec: ObservationSpec,
    mut produce_process: impl FnMut(ProcessRequest) -> Result<T, E>,
) -> Result<Vec<TargetObservation<T>>, E> {
    TARGET_FIXTURES
        .into_iter()
        .map(|fixture| {
            let request = |process| ProcessRequest { spec, fixture, process };
            Ok(TargetObservation {
                spec,
                fixture,
                processes: [
                    produce_process(request(ObservationProcess::First))?,
                    produce_process(request(ObservationProcess::Second))?,
                ],
            })
        })
        .collect()
}

#[test]
fn reporting_counts_add_canonical_equivalent_rows() {
    assert_eq!(
        sum_reporting_counts([("same identity".to_string(), 1), ("same identity".to_string(), 2)]),
        BTreeMap::from([("same identity".to_string(), 3)])
    );
}

#[test]
fn target_fixture_observations_call_the_process_producer_exactly_twice_per_fixture() {
    #[derive(Debug, PartialEq, Eq)]
    struct ProcessSentinel {
        invocation: usize,
        fixture: TargetFixture,
        process: ObservationProcess,
    }

    let mut invocations = 0;
    let observations = produce_target_observations(TARGET_OBSERVATION_SPEC, |request| {
        invocations += 1;
        Ok::<_, std::convert::Infallible>(ProcessSentinel {
            invocation: invocations,
            fixture: request.fixture,
            process: request.process,
        })
    })
    .expect("the sentinel producer is infallible");

    assert_eq!(observations.len(), 3, "one bundle belongs to each fixture");
    assert_eq!(invocations, 6, "each bundle needs two independent compiler processes");
    for (fixture_index, observation) in observations.iter().enumerate() {
        assert_eq!(observation.fixture, TARGET_FIXTURES[fixture_index]);
        assert_eq!(observation.spec, TARGET_OBSERVATION_SPEC);
        assert_eq!(observation.processes[0].fixture, observation.fixture);
        assert_eq!(observation.processes[1].fixture, observation.fixture);
        assert_eq!(observation.processes[0].process, ObservationProcess::First);
        assert_eq!(observation.processes[1].process, ObservationProcess::Second);
        assert_ne!(
            observation.processes[0].invocation, observation.processes[1].invocation,
            "a bundle must not clone one process result into both comparison slots"
        );
        assert_eq!(
            [observation.processes[0].invocation, observation.processes[1].invocation],
            [fixture_index * 2 + 1, fixture_index * 2 + 2],
            "fixture and process production order must remain deterministic"
        );
    }
}

fn compile_process_observation(request: ProcessRequest) -> Result<ProcessObservation, ObservationFailure> {
    let phase = request.process.phase();
    let trace = ScratchPath::new(&format!("fz2_target_{phase}"), ".jsonl");
    let backend = ScratchPath::new(&format!("fz2_target_{phase}"), ".backend");
    let invocation = request.spec.invocation(request.fixture, &trace, &backend);
    let output = invocation.command().output().map_err(|error| {
        observation_failure(
            request.spec,
            request.fixture,
            phase,
            "observation-production",
            format!("spawn compiler process: {error}"),
        )
    })?;
    if !output.status.success() {
        return Err(observation_failure(
            request.spec,
            request.fixture,
            phase,
            "observation-production",
            format!(
                "compiler process exited {:?}; stdout={:?} stderr={:?}",
                output.status.code(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            ),
        ));
    }

    let trace = read_observation(trace, request, "public trace")?;
    let backend = read_observation(backend, request, "backend dump")?;
    let report = std::panic::catch_unwind(|| CausalReport::derive(&parse_public_trace(&trace))).map_err(|payload| {
        let detail = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("non-string panic");
        observation_failure(
            request.spec,
            request.fixture,
            phase,
            "observation-production",
            format!("decode/replay public trace panicked: {detail}"),
        )
    })?;

    let stdout = String::from_utf8(output.stdout).map_err(|error| {
        observation_failure(
            request.spec,
            request.fixture,
            phase,
            "observation-production",
            format!("runtime stdout is not UTF-8: {error}"),
        )
    })?;
    Ok(ProcessObservation {
        stdout,
        stderr: output.stderr,
        report,
        backend: String::from_utf8(backend).map_err(|error| {
            observation_failure(
                request.spec,
                request.fixture,
                phase,
                "observation-production",
                format!("backend dump is not UTF-8: {error}"),
            )
        })?,
    })
}

fn run_fz2_without_color(args: &[&OsStr]) -> Output {
    Command::new(FZ2_BIN)
        .env("NO_COLOR", "1")
        .args(args)
        .output()
        .expect("invoke fz2 binary")
}

fn fixture_expected_stdout(path: &str) -> String {
    // Goldens are stem-scoped sidecars (`<stem>.expected.txt`), the same naming
    // `fixture_matrix` resolves via `sidecar_path`. The earlier `expected.txt`
    // sibling never existed, so every output-bearing fixture silently compared
    // against the empty string; fixtures that print nothing matched by accident.
    let fixture = Path::new(path);
    let stem = fixture
        .file_stem()
        .and_then(OsStr::to_str)
        .unwrap_or_else(|| panic!("fixture path has no stem: {path}"));
    let expected = fixture.with_file_name(format!("{stem}.expected.txt"));
    if expected.exists() {
        read_to_string(&expected).unwrap_or_else(|error| panic!("read {}: {error}", expected.display()))
    } else {
        String::new()
    }
}

/// Trailing-newline normalization, identical to `fixture_matrix`'s `normalize`:
/// a golden and a program's stdout that differ only by a final newline are the
/// same observation. Keeping this in step with the matrix means the two harnesses
/// judge fixture output by one rule instead of drifting apart.
fn normalize_stdout(s: &str) -> String {
    if s.is_empty() || s.ends_with('\n') {
        s.to_string()
    } else {
        format!("{s}\n")
    }
}

fn assert_successful_stdout(out: &Output, expected: &str, context: &str) {
    assert!(
        out.status.success(),
        "{context} should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        normalize_stdout(&String::from_utf8(out.stdout.clone()).expect("stdout is utf-8")),
        normalize_stdout(expected),
        "{context} should print the expected stdout"
    );
    assert!(
        out.stderr.is_empty(),
        "{context} should write nothing to stderr; got: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn assert_compiler2_telemetry(path: &Path, context: &str) {
    let log = read_to_string(path).unwrap_or_else(|error| panic!("read telemetry log {}: {error}", path.display()));
    assert!(
        log.contains("\"compiler2\""),
        "{context} should emit compiler2 telemetry; log=\n{log}",
    );
}

fn assert_bounded_public_trace(path: &Path, context: &str, max_events: usize, max_bytes: u64) {
    let log = read_to_string(path).unwrap_or_else(|error| panic!("read telemetry log {}: {error}", path.display()));
    assert!(
        log.lines().count() <= max_events,
        "{context} exceeded telemetry event budget: {} > {max_events}",
        log.lines().count()
    );
    assert!(
        metadata(path).expect("telemetry metadata").len() <= max_bytes,
        "{context} exceeded telemetry byte budget"
    );
    assert!(
        log.contains("\"pull\",\"session\""),
        "{context} needs a pull session signal"
    );
    assert!(
        log.contains("\"pull\",\"product\",\"settled\""),
        "{context} needs a settled product signal"
    );
    assert!(log.contains("\"job\""), "{context} needs job hotspot signal");
}

fn assert_lexer_passes_match_submitted_sources(path: &Path, context: &str, expected_sources: &[String]) {
    let log = read_to_string(path).unwrap_or_else(|error| panic!("read telemetry log {}: {error}", path.display()));
    let mut counts = BTreeMap::<String, usize>::new();
    for line in log.lines() {
        if !line.contains("\"name\":[\"fz\",\"lexer\",\"pass\"]") || !line.contains("\"kind\":\"span_start\"") {
            continue;
        }
        let source = json_string_field(line, "source_name")
            .unwrap_or_else(|| panic!("{context} lexer.pass span_start should carry source_name; line={line}"));
        *counts.entry(source).or_insert(0) += 1;
    }

    let mut expected = expected_sources.to_vec();
    expected.sort();
    let actual = counts.keys().cloned().collect::<Vec<_>>();
    assert_eq!(
        actual, expected,
        "{context} should lex exactly the submitted sources, with no fragment pseudo-sources; counts={counts:?}"
    );
    let pass_count = counts.values().sum::<usize>();
    assert_eq!(
        pass_count,
        expected_sources.len(),
        "{context} should lex each submitted source exactly once; counts={counts:?}"
    );
}

fn json_string_field(line: &str, field: &str) -> Option<String> {
    let marker = format!("\"{field}\":\"");
    let start = line.find(&marker)? + marker.len();
    let rest = &line[start..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

fn assert_source_production_telemetry(path: &Path, context: &str) {
    assert_compiler2_telemetry(path, context);
}

fn assert_native_backend_compile_telemetry(path: &Path, context: &str) {
    let log = read_to_string(path).unwrap_or_else(|error| panic!("read telemetry log {}: {error}", path.display()));
    assert!(
        log.contains("\"name\":[\"fz\",\"compiler2\",\"native_backend\",\"compile\"]"),
        "{context} should name the compiler2 native-backend boundary; log=\n{log}",
    );
    assert!(
        log.contains("\"name\":[\"fz\",\"codegen\",\"compile\"]"),
        "{context} should include the nested codegen compile span; log=\n{log}",
    );
}

fn assert_aot_link_telemetry(path: &Path, context: &str) {
    let log = read_to_string(path).unwrap_or_else(|error| panic!("read telemetry log {}: {error}", path.display()));
    for name in [
        r#""name":["fz","compiler2","aot","write_object"]"#,
        r#""name":["fz","compiler2","aot","resolve_runtime_archive"]"#,
        r#""name":["fz","compiler2","aot","link"]"#,
    ] {
        assert!(log.contains(name), "{context} should emit {name}; log=\n{log}");
    }
    // WHICH archive `fz2 build` may use is decided by the environment, not by
    // the build. A coverage run cannot link the embedded archive -- it is
    // instrumented -- so `runtime_archive_plan` deliberately rebuilds a clean
    // one into an isolated target dir. CI runs this whole suite under
    // `cargo llvm-cov`, so asserting "embedded" unconditionally asserts the
    // developer's environment rather than the contract. Assert the source the
    // environment mandates, and keep it exact in both directions so a build
    // that silently rebuilds outside coverage is still a failure.
    let expected_source = if coverage_environment() {
        "isolated_coverage_build"
    } else {
        "embedded"
    };
    assert!(
        log.contains(&format!(r#""source":"{expected_source}""#)),
        "{context} should resolve the {expected_source} runtime archive; log=\n{log}"
    );
}

/// Mirrors `aot_link::coverage_env_present`, which is crate-private and cannot
/// be reached from an integration test that observes `fz2` as a subprocess.
/// Both read the same four variables; they must agree.
fn coverage_environment() -> bool {
    fn mentions_coverage(name: &str) -> bool {
        std::env::var(name)
            .map(|value| value.contains("instrument-coverage") || value.contains("llvm-cov"))
            .unwrap_or(false)
    }
    std::env::var_os("CARGO_LLVM_COV").is_some()
        || std::env::var_os("LLVM_PROFILE_FILE").is_some()
        || mentions_coverage("RUSTFLAGS")
        || mentions_coverage("CARGO_ENCODED_RUSTFLAGS")
}

fn output_text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn assert_file_contains(path: &Path, needle: &str, context: &str) {
    let text = read_to_string(path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()));
    assert!(
        text.contains(needle),
        "{context} should contain `{needle}`; got:\n{text}"
    );
}

fn public_trace_ratchet(observation: &TargetObservation) -> Result<(), ObservationFailure> {
    let expected = fixture_expected_stdout(observation.fixture.golden);
    for (process, process_observation) in ObservationProcess::ALL.into_iter().zip(&observation.processes) {
        let phase = process.phase();
        let fail =
            |detail: String| observation_failure(observation.spec, observation.fixture, phase, "public-trace", detail);
        if normalize_stdout(&process_observation.stdout) != normalize_stdout(&expected) {
            return Err(fail(format!(
                "runtime stdout differs from the fixture golden: {:?}",
                process_observation.stdout
            )));
        }
        if !process_observation.stderr.is_empty() {
            return Err(fail(format!(
                "compiler process wrote stderr: {}",
                String::from_utf8_lossy(&process_observation.stderr)
            )));
        }
        let report = &process_observation.report;
        if report.recursive_search.searches == 0 {
            return Err(fail("recursive-search population is empty".to_string()));
        }
        if report.recursive_groups.is_empty() {
            return Err(fail("successful recursive publication population is empty".to_string()));
        }
        let settled_members = report.recursive_groups.values().map(Vec::len).sum::<usize>();
        let published_members = report.product_totals().recursive_members as usize;
        if settled_members != published_members {
            return Err(fail(format!(
                "recursive settlement membership ({settled_members}) differs from publication membership ({published_members})"
            )));
        }
        if let Some(gap) = report.undefined_first_uses.first() {
            return Err(fail(format!("public trace used an undefined raw id first: {gap:?}")));
        }
        if report.canon.types() == 0 || report.canon.functions() == 0 {
            return Err(fail("public trace canon dictionary is empty".to_string()));
        }
        if observation.fixture.source.ends_with("fz_f98_range_map_converges.fz")
            && let Some(unattributed) = report.uncaused.first()
        {
            return Err(fail(format!("evaluation is unattributed: {unattributed:?}")));
        }
    }
    Ok(())
}

fn causal_work_ratchet(observation: &TargetObservation) -> Result<(), ObservationFailure> {
    let fail = |detail: String| {
        observation_failure(
            observation.spec,
            observation.fixture,
            "cross-process-comparison",
            "causal-work",
            detail,
        )
    };
    let [first, second] = &observation.processes;
    if first.stdout != second.stdout {
        return Err(fail("runtime output moved across processes".to_string()));
    }
    let first = first.report.canonical_multiset();
    let second = second.report.canonical_multiset();
    if first.len() <= 1_000 {
        return Err(fail(format!(
            "canonical work comparand is vacuous: {} entries",
            first.len()
        )));
    }
    if first != second {
        let divergence = first
            .iter()
            .find(|(key, count)| second.get(*key) != Some(count))
            .or_else(|| second.iter().find(|(key, _)| !first.contains_key(*key)));
        return Err(fail(format!(
            "canonical work differs; first divergence: {divergence:?}"
        )));
    }
    Ok(())
}

fn backend_identity_ratchet(observation: &TargetObservation) -> Result<(), ObservationFailure> {
    let fail =
        |phase, detail| observation_failure(observation.spec, observation.fixture, phase, "backend-identity", detail);
    for (process, process_observation) in ObservationProcess::ALL.into_iter().zip(&observation.processes) {
        let phase = process.phase();
        if process_observation.backend.len() <= 1_000 {
            return Err(fail(
                phase,
                format!("backend dump is vacuous: {} bytes", process_observation.backend.len()),
            ));
        }
        if process_observation.backend.contains("Ty(") {
            return Err(fail(phase, "backend dump carries a raw type interner id".to_string()));
        }
    }

    let [first, second] = &observation.processes;
    if first.backend != second.backend {
        let divergence = first
            .backend
            .lines()
            .zip(second.backend.lines())
            .position(|(left, right)| left != right);
        return Err(fail(
            "cross-process-comparison",
            format!(
                "canonical backend differs first at line {divergence:?}: first={:?} second={:?}",
                divergence.and_then(|at| first.backend.lines().nth(at)),
                divergence.and_then(|at| second.backend.lines().nth(at)),
            ),
        ));
    }
    Ok(())
}

fn synthetic_process_observation(fixture: TargetFixture) -> ProcessObservation {
    ProcessObservation {
        stdout: fixture_expected_stdout(fixture.golden),
        stderr: Vec::new(),
        report: CausalReport::default(),
        backend: "x".repeat(1_001),
    }
}

#[test]
fn target_observation_consumer_failures_retain_exact_attribution() {
    let fixture = TARGET_FIXTURES[0];
    let base = synthetic_process_observation(fixture);

    let public = public_trace_ratchet(&TargetObservation {
        spec: TARGET_OBSERVATION_SPEC,
        fixture,
        processes: [base.clone(), base.clone()],
    })
    .expect_err("an empty public report must fail");
    assert_eq!(public.phase, "first-process");
    assert_eq!(public.ratchet, "public-trace");

    let mut changed_output = base.clone();
    changed_output.stdout.push('!');
    let causal = causal_work_ratchet(&TargetObservation {
        spec: TARGET_OBSERVATION_SPEC,
        fixture,
        processes: [base.clone(), changed_output],
    })
    .expect_err("different process output must fail");
    assert_eq!(causal.phase, "cross-process-comparison");
    assert_eq!(causal.ratchet, "causal-work");

    let mut changed_backend = base.clone();
    changed_backend.backend.push('!');
    let backend = backend_identity_ratchet(&TargetObservation {
        spec: TARGET_OBSERVATION_SPEC,
        fixture,
        processes: [base, changed_backend],
    })
    .expect_err("different backend artifacts must fail");
    assert_eq!(backend.phase, "cross-process-comparison");
    assert_eq!(backend.ratchet, "backend-identity");

    for failure in [public, causal, backend] {
        let context = failure.to_string();
        assert!(context.contains(fixture.source));
        assert!(context.contains("door=interp telemetry=public-jsonl dump=backend"));
        assert!(context.contains("phase="));
        assert!(context.contains("ratchet="));
    }
}

#[test]
fn observation_spec_moves_invocation_and_failure_context_together() {
    let changed = ObservationSpec {
        door: ObservationDoor::Run,
        telemetry: ObservationTelemetry::PublicJsonl,
        dump: ObservationDump::Native,
        environment: ObservationEnvironment {
            inherited: false,
            fixed_overrides: &[("FZ_OBSERVATION_TEST", "isolated")],
        },
    };
    let fixture = TARGET_FIXTURES[0];
    let trace = Path::new("trace.jsonl");
    let dump = Path::new("artifact.dump");
    let normal = TARGET_OBSERVATION_SPEC.invocation(fixture, trace, dump);
    let changed_invocation = changed.invocation(fixture, trace, dump);

    assert_ne!(changed_invocation, normal);
    let command = changed_invocation.command();
    assert_eq!(
        command.get_args().map(OsStr::to_owned).collect::<Vec<_>>(),
        [
            "--log-telemetry",
            "trace.jsonl",
            "run",
            "--dump",
            "native=artifact.dump",
            fixture.source,
        ]
        .map(OsString::from)
        .to_vec()
    );

    const AMBIENT_KEY: &str = "FZ_TFN31_AMBIENT_SENTINEL_7A16D2";
    const AMBIENT_VALUE: &str = "visible-only-when-inherited";
    let ambient_line = format!("{AMBIENT_KEY}={AMBIENT_VALUE}");
    let environment = |invocation: &ObservationInvocation| {
        let mut child = Command::new("/bin/sh");
        child.args(["-c", "/usr/bin/env"]);
        child.env(AMBIENT_KEY, AMBIENT_VALUE);
        let output = invocation
            .configure(child)
            .output()
            .expect("run controlled environment child");
        assert!(output.status.success(), "controlled environment child must succeed");
        String::from_utf8(output.stdout).expect("controlled environment is UTF-8")
    };
    let inherited_environment = environment(&normal);
    let fixed_environment = environment(&changed_invocation);
    assert!(
        inherited_environment.lines().any(|line| line == ambient_line),
        "an inherited observation environment must preserve the child's ambient sentinel"
    );
    assert!(
        fixed_environment.lines().all(|line| line != ambient_line),
        "a fixed observation environment must clear the child's ambient sentinel"
    );
    assert!(
        fixed_environment
            .lines()
            .any(|line| line == "FZ_OBSERVATION_TEST=isolated"),
        "a fixed observation environment must apply its declared overrides"
    );

    let failure = observation_failure(changed, fixture, "second-process", "probe", "deliberate failure");
    let context = failure.to_string();
    assert!(context.contains("door=run telemetry=public-jsonl dump=native"));
    assert!(context.contains("env=fixed+FZ_OBSERVATION_TEST=isolated"));
    assert!(context.contains("phase=second-process ratchet=probe"));
}

#[test]
fn observation_outputs_are_removed_when_partial_production_returns_early() {
    fn abandon_partial_outputs() -> Result<(), Vec<PathBuf>> {
        let trace = ScratchPath::new("fz2_target_early_error", ".jsonl");
        let backend = ScratchPath::new("fz2_target_early_error", ".backend");
        let paths = vec![trace.to_path_buf(), backend.to_path_buf()];
        write(&trace, b"partial trace").expect("write partial trace");
        write(&backend, b"partial backend").expect("write partial backend");
        Err(paths)
    }

    let paths = abandon_partial_outputs().expect_err("the partial producer deliberately returns early");

    assert!(
        paths.iter().all(|path| !path.exists()),
        "Drop must remove every owned output when production exits before consumption: {paths:?}"
    );
}

#[test]
fn a_scratch_path_is_removed_when_its_test_panics() {
    let mut leaked = PathBuf::new();
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let dir = ScratchPath::new("fz2_scratch_unwind", "");
        std::fs::create_dir(&dir).expect("create the scratch directory");
        leaked = dir.to_path_buf();
        std::panic::resume_unwind(Box::new("the test body fails"));
    }));
    assert!(unwound.is_err(), "the body unwinds");
    assert!(!leaked.exists(), "unwinding removed {}", leaked.display());
}

#[test]
fn target_observation_temp_files_have_parallel_collision_free_ownership() {
    let paths = std::thread::scope(|scope| {
        (0..32)
            .map(|_| {
                scope.spawn(|| {
                    let file = ScratchPath::new("fz2_target_parallel", ".tmp");
                    let path = file.to_path_buf();
                    write(&path, path.as_os_str().as_encoded_bytes()).expect("write owned temp output");
                    let bytes = std::fs::read(&path).expect("read owned temp output");
                    assert_eq!(bytes, path.as_os_str().as_encoded_bytes());
                    drop(file);
                    path
                })
            })
            .map(|thread| thread.join().expect("parallel temp owner"))
            .collect::<Vec<_>>()
    });
    assert_eq!(paths.iter().collect::<BTreeSet<_>>().len(), paths.len());
    assert!(paths.iter().all(|path| !path.exists()));
}

#[test]
fn help_lists_compiler2_commands_on_stdout() {
    for flag in ["help", "--help", "-h"] {
        let out = Command::new(FZ2_BIN)
            .arg(flag)
            .output()
            .unwrap_or_else(|error| panic!("spawn fz2 {flag}: {error}"));
        assert!(out.status.success(), "fz2 {flag} should exit 0, got {:?}", out.status);
        let stdout = String::from_utf8(out.stdout).expect("help is utf-8");
        for command in ["run", "build", "interp", "help"] {
            assert!(
                stdout.contains(command),
                "fz2 {flag} output should mention `{command}`; got:\n{stdout}"
            );
        }
        assert!(
            stdout.contains("--dump <spec>"),
            "fz2 {flag} output should mention the dump flag; got:\n{stdout}"
        );
        assert!(
            out.stderr.is_empty(),
            "fz2 {flag} should write nothing to stderr; got: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// A program that prints its own command line, written to a temp file.
fn argv_program() -> ScratchPath {
    let path = ScratchPath::new("fz2_cli_argv", ".fz");
    write(&path, "def main(), do: dbg(System.argv())\n").expect("write argv program");
    path
}

/// Everything after the source path is the program's, so a token spelled like
/// one of fz2's own options reaches `System.argv()` and fz2 acts on none of it.
#[test]
fn run_and_interp_hand_every_token_after_the_path_to_the_program() {
    let program = argv_program();
    for command in ["run", "interp"] {
        let out = run_fz2(&[
            OsStr::new(command),
            program.as_os_str(),
            OsStr::new("--emit=stats"),
            OsStr::new("--log-telemetry"),
            OsStr::new("--dump"),
            OsStr::new("--"),
            OsStr::new("-o"),
        ]);
        assert!(out.status.success(), "{command}: {}", output_text(&out));
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "[\"--emit=stats\", \"--log-telemetry\", \"--dump\", \"--\", \"-o\"]\n",
            "{command}: the program reads its arguments verbatim"
        );
        assert!(
            !String::from_utf8_lossy(&out.stderr).contains("telemetry stats"),
            "{command}: `--emit=stats` after the path is the program's, so fz2 prints no stats table: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// How a program whose main ends by an uncaught `exit` or `throw` ends the
/// process, on every door: the status Elixir's CLI gives, and the line it
/// prints (none for a shutdown).
#[test]
fn a_main_that_exits_or_throws_ends_the_process_with_elixirs_status_and_line() {
    let cases: [(&str, i32, &str); 7] = [
        ("exit(:normal)", 0, ""),
        ("exit(:shutdown)", 0, ""),
        ("exit({:shutdown, 7})", 7, ""),
        ("exit({:shutdown, 1})", 1, ""),
        ("exit(:boom)", 1, "** (exit) :boom\n"),
        ("throw({:ball, 1})", 1, "** (throw) {:ball, 1}\n"),
        ("raise \"boom\"", 1, "** (RuntimeError) boom\n"),
    ];
    for (body, status, line) in cases {
        let source = ScratchPath::new("fz2_exit_status", ".fz");
        write(&source, format!("def main() do\n  dbg(:before)\n  {body}\nend\n")).expect("write exit program");
        let binary = ScratchPath::new("fz2_exit_status", ".bin");
        let built = run_fz2(&[
            OsStr::new("build"),
            source.as_os_str(),
            OsStr::new("-o"),
            binary.as_os_str(),
        ]);
        assert!(built.status.success(), "build {body}: {}", output_text(&built));
        let outs = [
            ("run", run_fz2(&[OsStr::new("run"), source.as_os_str()])),
            ("interp", run_fz2(&[OsStr::new("interp"), source.as_os_str()])),
            ("build", Command::new(&binary).output().expect("run the built program")),
        ];
        for (door, out) in outs {
            assert_eq!(out.status.code(), Some(status), "{door} {body}: {}", output_text(&out));
            assert_eq!(String::from_utf8_lossy(&out.stdout), ":before\n", "{door} {body}");
            assert_eq!(String::from_utf8_lossy(&out.stderr), line, "{door} {body}");
        }
    }
}

/// How `System.halt` ends the process on every door: Elixir's status, output
/// flushed up to the halt, and nothing after it runs, not a `catch`, not an
/// `after`, not another process.
#[test]
fn a_halt_ends_the_process_with_its_status_and_flushed_output() {
    let argument_error =
        "** (ArgumentError) errors were found at the given arguments:\n\n  * 1st argument: invalid status\n\n";
    let cases: [(&str, &str, i32, &str, &str); 6] = [
        (
            "halt(3) after a partial line",
            "IO.puts(\"line\")\n  IO.write(\"partial\")\n  System.halt(3)\n  IO.puts(\"unreached\")",
            3,
            "line\npartial",
            "",
        ),
        ("halt()", "System.halt()\n  IO.puts(\"unreached\")", 0, "", ""),
        ("halt(300)", "System.halt(300)", 44, "", ""),
        (
            "halt inside try, catch and after",
            "try do\n    System.halt(2)\n  catch\n    _, _ -> IO.puts(\"catch ran\")\n  after\n    IO.puts(\"after ran\")\n  end",
            2,
            "",
            "",
        ),
        (
            "halt from a spawned child while main waits",
            "spawn(fn -> System.halt(4) end)\n  receive do\n    :never -> IO.puts(\"unreached\")\n  after\n    5000 -> IO.puts(\"timed out\")\n  end",
            4,
            "",
            "",
        ),
        ("halt(-1)", "System.halt(-1)", 1, "", argument_error),
    ];
    for (name, body, status, stdout, stderr) in cases {
        let source = ScratchPath::new("fz2_halt", ".fz");
        write(&source, format!("def main() do\n  {body}\nend\n")).expect("write halt program");
        let binary = ScratchPath::new("fz2_halt", ".bin");
        let built = run_fz2(&[
            OsStr::new("build"),
            source.as_os_str(),
            OsStr::new("-o"),
            binary.as_os_str(),
        ]);
        assert!(built.status.success(), "build {name}: {}", output_text(&built));
        let outs = [
            ("run", run_fz2(&[OsStr::new("run"), source.as_os_str()])),
            ("interp", run_fz2(&[OsStr::new("interp"), source.as_os_str()])),
            ("build", Command::new(&binary).output().expect("run the built program")),
        ];
        for (door, out) in outs {
            assert_eq!(out.status.code(), Some(status), "{door} {name}: {}", output_text(&out));
            assert_eq!(String::from_utf8_lossy(&out.stdout), stdout, "{door} {name}");
            assert_eq!(String::from_utf8_lossy(&out.stderr), stderr, "{door} {name}");
        }
    }
}

/// Before the source path the same spelling is fz2's own option.
#[test]
fn global_options_before_the_path_still_mean_what_they_say() {
    let program = argv_program();
    for args in [
        vec![OsStr::new("--emit=stats"), OsStr::new("run"), program.as_os_str()],
        vec![OsStr::new("run"), OsStr::new("--emit=stats"), program.as_os_str()],
    ] {
        let out = run_fz2(&args);
        assert!(out.status.success(), "{}", output_text(&out));
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "[]\n",
            "no arguments were given to the program"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("telemetry stats"),
            "`--emit=stats` before the path prints the stats table: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn an_unknown_option_before_the_path_is_still_refused() {
    let program = argv_program();
    for command in ["run", "interp"] {
        let out = run_fz2(&[OsStr::new(command), OsStr::new("--bogus"), program.as_os_str()]);
        assert_eq!(out.status.code(), Some(2), "{command}: {}", output_text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("unknown arg `--bogus`"),
            "{command}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Arguments are bytes, not Rust strings: one that is not UTF-8 reaches the
/// program intact instead of crashing fz2.
#[test]
fn a_non_utf8_program_argument_reaches_the_program_as_bytes() {
    use std::os::unix::ffi::OsStrExt as _;
    let path = ScratchPath::new("fz2_cli_bytes", ".fz");
    write(
        &path,
        "def main(), do: dbg(Enum.map(System.argv(), fn arg -> byte_size(arg) end))\n",
    )
    .expect("write");
    for command in ["run", "interp"] {
        let out = run_fz2(&[
            OsStr::new(command),
            path.as_os_str(),
            OsStr::from_bytes(&[0xff, 0xfe, b'a']),
        ]);
        assert!(out.status.success(), "{command}: {}", output_text(&out));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "[3]\n", "{command}");
    }
}

/// `fz.runtime.execution_ready` is the boundary between compiling a program and
/// running it. The fixture matrix pins where the readiness BYTE falls against a
/// real compile; what only the stream can show is where the EVENT falls against
/// the compiler's own work, in emission order inside one process.
#[test]
fn execution_ready_separates_the_compile_from_the_program() {
    let source_path = ScratchPath::new("fz2_execution_ready", ".fz");
    write(&source_path, "def main(), do: dbg(1 + 1)\n").expect("write execution-ready fixture");

    for (command, product, program_events) in [
        (
            "run",
            "fz.compiler2.native_backend.compile",
            &["fz.runtime.process_exited", "fz.runtime.run_ended"][..],
        ),
        (
            "interp",
            "fz.compiler2.backend_request.finished",
            &[
                "fz.runtime.interp_ran",
                "fz.runtime.process_exited",
                "fz.runtime.run_ended",
            ][..],
        ),
    ] {
        let telemetry_path = ScratchPath::new(&format!("fz2_execution_ready_{command}"), ".jsonl");
        let out = run_fz2(&[
            OsStr::new("--log-telemetry"),
            telemetry_path.as_os_str(),
            OsStr::new(command),
            source_path.as_os_str(),
        ]);
        assert_successful_stdout(&out, "2\n", &format!("fz2 {command}"));

        // Read the finished log: the public writer is buffered and flushes its
        // tail when the compiler process drops it.
        let log = read(&telemetry_path).unwrap_or_else(|error| {
            panic!("read telemetry log {}: {error}", telemetry_path.display());
        });
        let names = parse_public_trace(&log)
            .iter()
            .map(|event| event.name.join("."))
            .collect::<Vec<_>>();

        let boundaries = names
            .iter()
            .enumerate()
            .filter(|(_, name)| name.as_str() == "fz.runtime.execution_ready")
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        assert_eq!(
            boundaries.len(),
            1,
            "fz2 {command} should announce one execution-ready boundary; got {boundaries:?} in {names:?}"
        );
        let boundary = boundaries[0];

        let after = names[boundary + 1..]
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        assert_eq!(
            after,
            program_events.iter().copied().collect::<BTreeSet<_>>(),
            "fz2 {command} should do nothing but run the program after the boundary"
        );

        // The set above is only meaningful if the compile is in the stream at
        // all: the door's own product event proves it, and precedes the
        // boundary like everything else the compiler did.
        let product_at = names
            .iter()
            .rposition(|name| name == product)
            .unwrap_or_else(|| panic!("fz2 {command} should emit {product}"));
        assert!(
            product_at < boundary,
            "fz2 {command} should finish {product} before the boundary; last at {product_at}, boundary at {boundary}"
        );
    }
}

#[test]
fn run_and_interp_stay_on_compiler2_telemetry() {
    let source_path = ScratchPath::new("fz2_enum_reduce", ".fz");
    write(
        &source_path,
        r#"
def main(), do: Enum.reduce([1, 2, 3, 4, 5], 0, fn (x, acc) -> x + acc end)
"#,
    )
    .expect("write Compiler2 run fixture");

    for command in ["run", "interp"] {
        let telemetry_path = ScratchPath::new(&format!("fz2_{command}"), ".jsonl");
        let expected_lexer_sources = vec![
            source_path.to_string_lossy().into_owned(),
            "runtime:runtime.fz".to_string(),
            "runtime:Enum.fz".to_string(),
            "runtime:Enumerable.fz".to_string(),
            "runtime:Kernel.fz".to_string(),
            "runtime::lists.fz".to_string(),
            "runtime:Exception.fz".to_string(),
            "runtime:ArithmeticError.fz".to_string(),
            "runtime:ErlangError.fz".to_string(),
            "runtime:ArgumentError.fz".to_string(),
        ];
        let out = run_fz2(&[
            OsStr::new("--log-telemetry"),
            telemetry_path.as_os_str(),
            OsStr::new(command),
            source_path.as_os_str(),
        ]);
        assert!(
            out.status.success(),
            "fz2 {command} should succeed; stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_compiler2_telemetry(&telemetry_path, &format!("fz2 {command}"));
        assert_lexer_passes_match_submitted_sources(
            &telemetry_path,
            &format!("fz2 {command}"),
            &expected_lexer_sources,
        );
    }
}

#[test]
fn widening_withdraws_the_refusal_from_the_job_that_held_it() {
    let log = ScratchPath::new("fz2_refusal_lifecycle", ".jsonl");
    let output = run_fz2(&[
        "--log-telemetry".as_ref(),
        log.as_os_str(),
        "interp".as_ref(),
        "fixtures/02301_a_forwarded_recursive_map_can_widen_an_earlier_result.fz".as_ref(),
        "ab".as_ref(),
        "cd".as_ref(),
    ]);
    assert_successful_stdout(&output, ":ab\n~c\"abcd\"\n", "widening the recursive map");
    let events = parse_public_trace(&read(&log).expect("read refusal trace"));
    let changes: Vec<_> = events
        .iter()
        .filter(|event| event.name.get(2).is_some_and(|part| part == "refusal"))
        .collect();
    assert_eq!(changes.len(), 2, "one provisional claim enters and leaves the ledger");
    assert_eq!(changes[0].name.last().unwrap(), "held");
    assert_eq!(changes[1].name.last().unwrap(), "withdrawn");
    let owner = changes[0].metadata.get("job").expect("the claim identifies its owner");
    assert_eq!(owner["kind"], "AnalyzeActivation");
    assert_eq!(
        changes[1].metadata.get("job"),
        Some(owner),
        "the same activation withdrew its claim"
    );
}

#[test]
fn compiler2_pull_telemetry_is_bounded_and_keeps_public_trace_signals() {
    // The public trace carries one `work_graph.applied` per applied job plus product
    // settlement/cache/displacement events, the drain arbiter's `work_graph.quiesced` steps,
    // and one `fz.compiler2.canon.*` line per distinct raw id so the log is a self-contained
    // dictionary, so events and bytes scale with work done. The semantic fixpoint's own ascent
    // is public too: `return_type.defined`, `activation_analysis.defined` and
    // `callsite.defined`, one event per round that moves a return and per claim that drove it.
    // `==` carries a typed clause per numeric pair, and 00181 compares, so its stream carries
    // that family's completions. The bounds keep four percent of headroom while unrelated
    // public-stream creep still trips.
    for (fixture, max_events, max_bytes) in [
        ("fixtures/00181_enum_reduce_operator_ref.fz", 9_364, 5_040 * 1024),
        ("fixtures/00009_no_runtime.fz", 548, 256 * 1024),
    ] {
        let telemetry_path = ScratchPath::new("fz2_bounded_pull", ".jsonl");
        let output = run_fz2(&[
            OsStr::new("--log-telemetry"),
            telemetry_path.as_os_str(),
            OsStr::new("interp"),
            OsStr::new(fixture),
        ]);
        assert_successful_stdout(&output, &fixture_expected_stdout(fixture), fixture);
        assert_bounded_public_trace(&telemetry_path, fixture, max_events, max_bytes);
    }
}

/// One immutable observation bundle now feeds the public-trace, causal-work,
/// and canonical-backend ratchets. Each fixture is still compiled in two
/// SEPARATE processes: `RandomState` must reseed across the comparison boundary,
/// and the logs must translate their own raw arena ids. What disappeared is the
/// second three-fixture producer loop that recompiled the same process/config/
/// front-door observations solely so another pure assertion could read them.
///
/// Work counts only — no wall-clock quantity appears in the comparand.
#[test]
fn target_fixture_public_causal_and_backend_observations_are_reproducible() {
    let observations = produce_target_observations(TARGET_OBSERVATION_SPEC, compile_process_observation)
        .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        observations.len(),
        3,
        "the three byte-identical fixture/config/front-door keys need three bundle productions"
    );
    assert_eq!(
        observations
            .iter()
            .map(|observation| observation.processes.len())
            .sum::<usize>(),
        6,
        "each bundle must retain two separate-process observations"
    );
    // Every `runtime_demand_walks` pin is lower than it was before Kernel's
    // arithmetic externs declared their failure: no result-decoding function
    // body is walked.
    for process_index in 0..2 {
        let aggregate_walks = observations
            .iter()
            .map(|observation| {
                observation.processes[process_index]
                    .report
                    .formula_totals()
                    .runtime_demand_evaluations
            })
            .sum::<u64>();
        assert_eq!(
            // The sum of the three fixtures' own `runtime_demand_walks`, read
            // back out of the retained bundles. Both processes of a bundle
            // must reach it, so a walk that depends on hash seeding or process
            // order shows up here.
            aggregate_walks,
            TARGET_FIXTURES
                .iter()
                .map(|target| target.runtime_demand_walks)
                .sum::<u64>(),
            "the same retained observations own the aggregate work pin"
        );
        assert!(
            aggregate_walks < 2034,
            "complete capture retention and feedback removal must reduce total work, even where exact late edges add local work"
        );
    }

    for observation in &observations {
        public_trace_ratchet(observation).unwrap_or_else(|error| panic!("{error}"));
        causal_work_ratchet(observation).unwrap_or_else(|error| panic!("{error}"));
        backend_identity_ratchet(observation).unwrap_or_else(|error| panic!("{error}"));
        for process in &observation.processes {
            let walks = process.report.formula_totals().runtime_demand_evaluations;
            assert_eq!(
                walks, observation.fixture.runtime_demand_walks,
                "{}: actual RuntimeDemand body walks",
                observation.fixture.source
            );
            if observation.spec.door == observation.fixture.mainline_runtime_demand_door {
                assert!(
                    walks < observation.fixture.mainline_runtime_demand_walks,
                    "{}: actual body walks must beat mainline cone derivations at the same door",
                    observation.fixture.source
                );
            }
            for (formula, work) in &process.report.formulas {
                if formula.contains("\"kind\":\"DeriveRuntimeDemand\"") {
                    assert_eq!(
                        (work.readiness_caused, work.uncaused),
                        (0, 0),
                        "{formula}: every non-initial demand job must name changed content"
                    );
                }
            }
        }
    }
}

/// A callable entered at several surfaces that no call names asks for all of its
/// targets in one fact. The fact is keyed by those surfaces, so two processes,
/// each with its own hash seeds and type ids, must name it the same way.
#[test]
fn a_callable_entered_at_several_surfaces_is_asked_about_the_same_way_in_every_process() {
    let asked = || {
        let log = ScratchPath::new("fz2_construction_targets", ".jsonl");
        let fixture = "fixtures/01425_callable_union_capture_containment.fz";
        let output = run_fz2(&[
            "--log-telemetry".as_ref(),
            log.as_os_str(),
            "interp".as_ref(),
            fixture.as_ref(),
        ]);
        assert_successful_stdout(&output, &fixture_expected_stdout(fixture), fixture);
        let trace = read(&log).expect("read the public trace");
        CausalReport::derive(&parse_public_trace(&trace))
            .formulas
            .into_keys()
            .filter(|job| job.contains("\"kind\":\"DeriveCallableConstructionTargets\""))
            .collect::<BTreeSet<_>>()
    };
    let (first, second) = (asked(), asked());
    assert_eq!(first, second, "the surfaces read the same in every process");
    assert!(
        first.iter().any(|job| job.matches("\"surface\":").count() > 1),
        "one fact covers several surfaces together: {first:#?}"
    );
    assert!(
        first.iter().all(|job| !job.contains("?ty:")),
        "every surface's type is named: {first:#?}"
    );
}

#[test]
fn build_accepts_repeated_dump_specs_with_extension_or_kind_override() {
    let source_path = ScratchPath::new("fz2_dump_build", ".fz");
    let output_path = ScratchPath::new("fz2_dump_build", ".out");
    let types_path = ScratchPath::new("fz2_dump_types", ".types");
    let activations_path = ScratchPath::new("fz2_dump_activations", ".txt");
    let native_path = ScratchPath::new("fz2_dump_native", ".native");
    let fnir_path = ScratchPath::new("fz2_dump_fnir", ".txt");
    let clif_path = ScratchPath::new("fz2_dump_clif", ".clif");
    let activations_spec = format!("activations={}", activations_path.display());
    let fnir_spec = format!("fnir={}", fnir_path.display());

    write(&source_path, "def main(), do: 42\n").expect("write dump fixture");

    let out = run_fz2(&[
        OsStr::new("build"),
        OsStr::new("--dump"),
        types_path.as_os_str(),
        OsStr::new("--dump"),
        OsStr::new(&activations_spec),
        OsStr::new("--dump"),
        native_path.as_os_str(),
        OsStr::new("--dump"),
        OsStr::new(&fnir_spec),
        OsStr::new("--dump"),
        clif_path.as_os_str(),
        source_path.as_os_str(),
        OsStr::new("-o"),
        output_path.as_os_str(),
    ]);

    assert!(
        out.status.success(),
        "fz2 build with dumps should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(metadata(&output_path).is_ok(), "build should produce the linked output");
    assert_file_contains(&types_path, "main/0[] =>", "types dump");
    assert_file_contains(&activations_path, "main/0[]", "activations dump");
    assert_file_contains(&native_path, "NativeProgram", "native dump");
    assert_file_contains(&fnir_path, "FnIr", "fnir dump");
    assert_file_contains(&clif_path, "function", "clif dump");
}

#[test]
fn quicksort_run_lexes_each_source_once() {
    let telemetry_path = ScratchPath::new("fz2_quicksort", ".jsonl");
    let fixture = "fixtures/01577_quicksort.fz";
    let expected_lexer_sources = vec![
        format!("{}/{fixture}", env!("CARGO_MANIFEST_DIR")),
        "runtime:runtime.fz".to_string(),
        "runtime:Kernel.fz".to_string(),
        "runtime:System.fz".to_string(),
        "runtime:IO.fz".to_string(),
        "runtime:String.Chars.fz".to_string(),
        "runtime:Exception.fz".to_string(),
        "runtime:ArgumentError.fz".to_string(),
        "runtime:ArithmeticError.fz".to_string(),
        "runtime:ErlangError.fz".to_string(),
        "runtime:Protocol.UndefinedError.fz".to_string(),
    ];

    let out = run_fz2(&[
        OsStr::new("--log-telemetry"),
        telemetry_path.as_os_str(),
        OsStr::new("run"),
        OsStr::new("--count"),
        OsStr::new("memory"),
        OsStr::new(fixture),
    ]);
    assert!(
        out.status.success(),
        "fz2 quicksort run should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_compiler2_telemetry(&telemetry_path, "fz2 run quicksort");
    assert_lexer_passes_match_submitted_sources(&telemetry_path, "fz2 run quicksort", &expected_lexer_sources);
    assert_native_backend_compile_telemetry(&telemetry_path, "fz2 run quicksort");
}

/// The same build command yields the same compile every time. Each `fz2` process
/// gets its own hash seed, and a build that depended on it once produced 2.5MB
/// telemetry logs on one run and 700MB runaways on the next. Twenty builds of
/// quicksort must each leave a small log, all with event counts in a tight band.
#[test]
fn twenty_builds_of_quicksort_leave_small_logs_of_the_same_size() {
    let fixture = "fixtures/01577_quicksort.fz";
    let mut line_counts = Vec::new();
    for run in 0..20 {
        let log = ScratchPath::new("fz2_stable_build", ".jsonl");
        let out_bin = ScratchPath::new("fz2_stable_build", ".bin");
        let build = run_fz2(&[
            OsStr::new("--log-telemetry"),
            log.as_os_str(),
            OsStr::new("build"),
            OsStr::new(fixture),
            OsStr::new("-o"),
            out_bin.as_os_str(),
        ]);
        assert!(
            build.status.success(),
            "build {run} should succeed; stderr={:?}",
            String::from_utf8_lossy(&build.stderr)
        );
        let bytes = metadata(&log).expect("telemetry log").len();
        assert!(
            bytes < 8 * 1024 * 1024,
            "build {run}: telemetry log must stay in the megabytes, was {bytes} bytes"
        );
        line_counts.push(read_to_string(&log).expect("read log").lines().count());
    }
    let min = *line_counts.iter().min().expect("runs");
    let max = *line_counts.iter().max().expect("runs");
    assert!(
        max <= min + min / 10,
        "event counts must stay in a tight band: {line_counts:?}"
    );
}

/// A built program is a function of its source and of the runtime archive's bytes,
/// not of where that archive lives: two byte-identical copies of the archive in
/// different directories link the same executable.
#[test]
fn byte_identical_runtime_archives_in_different_directories_build_byte_identical_programs() {
    let source_path = ScratchPath::new("fz2_archive_path", ".fz");
    let out_bin = ScratchPath::new("fz2_archive_path", ".bin");
    write(&source_path, "def main(), do: 7\n").expect("write the program");
    let archive = read(env!("FZ_AOT_EMBEDDED_RUNTIME_STATICLIB")).expect("read the runtime archive");
    let directories = [
        ScratchPath::new("fz2_archive_here", ""),
        ScratchPath::new("fz2_archive_somewhere_else", ""),
    ];
    let builds: Vec<Vec<u8>> = directories
        .iter()
        .map(|directory| {
            std::fs::create_dir(directory).expect("make the archive's directory");
            let copy = directory.join("libfz_runtime.a");
            write(&copy, &archive).expect("copy the runtime archive");
            let build = Command::new(FZ2_BIN)
                .env("FZ_AOT_RUNTIME_STATICLIB", &copy)
                .args([
                    OsStr::new("build"),
                    source_path.as_os_str(),
                    OsStr::new("-o"),
                    out_bin.as_os_str(),
                ])
                .output()
                .expect("invoke fz2 binary");
            assert!(
                build.status.success(),
                "build linking {} should succeed; stderr={:?}",
                copy.display(),
                String::from_utf8_lossy(&build.stderr)
            );
            read(&out_bin).expect("read the built binary")
        })
        .collect();
    assert!(
        builds[0] == builds[1],
        "the archive's directory must not reach the built program; sizes {:?}",
        builds.iter().map(Vec::len).collect::<Vec<_>>()
    );
}

/// A built program is a function of its source, not of the file name it is
/// written to: the same program built under two names is the same bytes.
#[test]
fn a_program_built_under_two_file_names_is_the_same_bytes() {
    let source_path = ScratchPath::new("fz2_output_name", ".fz");
    write(&source_path, "def main(), do: 7\n").expect("write the program");
    let names = [
        ScratchPath::new("fz2_output_name_one", ".bin"),
        ScratchPath::new("fz2_output_name_another", ".bin"),
    ];
    let builds: Vec<Vec<u8>> = names
        .iter()
        .map(|out_bin| {
            let build = run_fz2(&[
                OsStr::new("build"),
                source_path.as_os_str(),
                OsStr::new("-o"),
                out_bin.as_os_str(),
            ]);
            assert!(
                build.status.success(),
                "build to {} should succeed; stderr={:?}",
                out_bin.display(),
                String::from_utf8_lossy(&build.stderr)
            );
            read(out_bin).expect("read the built binary")
        })
        .collect();
    assert!(
        builds[0] == builds[1],
        "the output's file name must not reach the built program; sizes {:?}",
        builds.iter().map(Vec::len).collect::<Vec<_>>()
    );
}

/// Building the same program again yields the same bytes: no emitted symbol, shim order
/// or data object depends on the per-process hash seed.
#[test]
fn three_builds_of_a_program_with_several_back_edge_loops_are_byte_identical() {
    let source_path = ScratchPath::new("fz2_identical_build", ".fz");
    let out_bin = ScratchPath::new("fz2_identical_build", ".bin");
    write(
        &source_path,
        "def a(0, acc), do: acc\ndef a(n, acc), do: a(n - 1, acc + 1)\n\
         def b(0, acc), do: acc\ndef b(n, acc), do: b(n - 1, acc + 2)\n\
         def c(0, acc), do: acc\ndef c(n, acc), do: c(n - 1, acc + 3)\n\
         def d(0, acc), do: acc\ndef d(n, acc), do: d(n - 1, acc + 4)\n\
         def main(), do: a(3, 0) + b(3, 0) + c(3, 0) + d(3, 0)\n",
    )
    .expect("write the program");
    let builds: Vec<Vec<u8>> = (0..3)
        .map(|run| {
            let build = run_fz2(&[
                OsStr::new("build"),
                source_path.as_os_str(),
                OsStr::new("-o"),
                out_bin.as_os_str(),
            ]);
            assert!(
                build.status.success(),
                "build {run} should succeed; stderr={:?}",
                String::from_utf8_lossy(&build.stderr)
            );
            read(&out_bin).expect("read the built binary")
        })
        .collect();
    assert!(
        builds.iter().all(|bytes| bytes == &builds[0]),
        "builds must be byte-identical; sizes {:?}",
        builds.iter().map(Vec::len).collect::<Vec<_>>()
    );
}

/// A profile or a backtrace of a built program names what the program's author
/// wrote: each compiled function's symbol carries its source name after its id.
#[test]
fn a_built_binarys_symbols_name_the_source_functions() {
    use object::{Object, ObjectSymbol};

    let source_path = ScratchPath::new("fz2_symbols", ".fz");
    let out_bin = ScratchPath::new("fz2_symbols", ".bin");
    write(
        &source_path,
        "def countdown(0), do: 0\ndef countdown(n), do: countdown(n - 1)\ndef main(), do: countdown(3)\n",
    )
    .expect("write the program");
    let build = run_fz2(&[
        OsStr::new("build"),
        source_path.as_os_str(),
        OsStr::new("-o"),
        out_bin.as_os_str(),
    ]);
    assert!(
        build.status.success(),
        "fz2 build should succeed; stderr={:?}",
        String::from_utf8_lossy(&build.stderr)
    );

    let bytes = read(&out_bin).expect("read the built binary");
    let binary = object::File::parse(&*bytes).expect("parse the built binary");
    let compiled: Vec<String> = binary
        .symbols()
        .filter_map(|symbol| symbol.name().ok().map(|name| name.trim_start_matches('_').to_string()))
        .filter(|name| name.starts_with("fz_fn_"))
        .collect();

    let names_function = |function: &str| {
        compiled.iter().any(|symbol| {
            let after_id = symbol["fz_fn_".len()..].trim_start_matches(|c: char| c.is_ascii_digit());
            after_id.starts_with(&format!("_{function}"))
        })
    };
    assert!(
        names_function("countdown") && names_function("main"),
        "the binary's compiled-function symbols should name `countdown` and `main`: {compiled:?}"
    );
}

/// A source is named by where it is and not by how the command line spells it,
/// as in Elixir: in what the program reads and in what a message shows.
#[test]
fn a_source_is_named_with_the_dots_of_its_path_resolved() {
    let directory = ScratchPath::new("fz2_spelled", "");
    std::fs::create_dir_all(directory.join("sub")).expect("make the source's directory");
    let source = directory.join("named.fz");
    let spelled = directory.join("sub/../named.fz");

    write(&source, "def main(), do: IO.puts(__ENV__.file)\n").expect("write the program");
    let ran = run_fz2_without_color(&[OsStr::new("run"), spelled.as_os_str()]);
    assert_successful_stdout(&ran, &format!("{}\n", source.display()), "fz2 run of a path with `..`");

    write(&source, "def main(), do: missing\n").expect("write the refused program");
    let refused = output_text(&run_fz2_without_color(&[OsStr::new("run"), spelled.as_os_str()]));
    assert!(
        refused.contains(&format!("--> {}:1:17", source.display())),
        "the message names the source with its dots resolved; output={refused}"
    );
}

#[test]
fn build_stays_on_compiler2_telemetry_and_links_a_native_binary() {
    let source_path = ScratchPath::new("fz2_build", ".fz");
    let out_bin = ScratchPath::new("fz2_build", ".bin");
    let telemetry_path = ScratchPath::new("fz2_build", ".jsonl");
    write(&source_path, "def main(), do: 0\n").expect("write Compiler2 build fixture");

    let build = Command::new(FZ2_BIN)
        .current_dir(temp_dir())
        .env("CARGO", "/definitely/not/cargo")
        .args([
            OsStr::new("--log-telemetry"),
            telemetry_path.as_os_str(),
            OsStr::new("build"),
            source_path.as_os_str(),
            OsStr::new("-o"),
            out_bin.as_os_str(),
        ])
        .output()
        .expect("invoke fz2 binary outside its build directory");
    assert!(
        build.status.success(),
        "fz2 build should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    assert_compiler2_telemetry(&telemetry_path, "fz2 build");
    assert_aot_link_telemetry(&telemetry_path, "fz2 build");
    assert!(
        metadata(&out_bin).is_ok(),
        "fz2 build should produce a linked native binary at {}",
        out_bin.display()
    );

    let run = Command::new(&out_bin).output().expect("run fz2-built binary");
    assert!(
        run.status.success(),
        "fz2-built binary should run successfully; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn run_and_interp_execute_map_struct_and_bitstring_fixtures() {
    for fixture in [
        "fixtures/01545_map_three_path_parity.fz",
        "fixtures/01445_defstruct_runtime.fz",
        "fixtures/01643_utf8_smart_constructor.fz",
    ] {
        let expected = fixture_expected_stdout(fixture);
        for command in ["run", "interp"] {
            let out = run_fz2(&[OsStr::new(command), OsStr::new(fixture)]);
            assert_successful_stdout(&out, &expected, &format!("fz2 {command} {fixture}"));
        }
    }
}

#[test]
fn run_and_interp_execute_source_production_macro_and_sugar_fixtures() {
    for fixture in [
        "fixtures/01533_macro_inc.fz",
        "fixtures/01441_cross_module_macro.fz",
        "fixtures/01505_item_macro_source.fz",
        "fixtures/01571_pipe_headless_case.fz",
        "fixtures/01526_lambda_sugars.fz",
        "fixtures/01570_operator_sugars.fz",
    ] {
        let expected = fixture_expected_stdout(fixture);
        for command in ["run", "interp"] {
            let telemetry_path = ScratchPath::new("fz2_source_production", ".jsonl");
            let out = run_fz2(&[
                OsStr::new("--log-telemetry"),
                telemetry_path.as_os_str(),
                OsStr::new(command),
                OsStr::new(fixture),
            ]);
            assert_successful_stdout(&out, &expected, &format!("fz2 {command} {fixture}"));
            assert_source_production_telemetry(&telemetry_path, &format!("fz2 {command} {fixture}"));
        }
    }
}

#[test]
fn a_failed_build_still_reports_a_map_warning_in_a_reached_callee() {
    let source = ScratchPath::new("fz2_reached_warning", ".fz");
    let binary = ScratchPath::new("fz2_reached_warning", ".bin");
    write(
        &source,
        r#"def read(m), do: m.a
def main() do
  read(if hd(System.argv()) == "map", do: %{a: 0}, else: 7)
  1 + :oops
end
"#,
    )
    .unwrap();
    let output = run_fz2_without_color(&[
        OsStr::new("build"),
        source.as_os_str(),
        OsStr::new("-o"),
        binary.as_os_str(),
    ]);
    let diagnostics = String::from_utf8(output.stderr).unwrap();
    assert!(!output.status.success());
    assert!(diagnostics.contains("error[spec/violation]"), "{diagnostics}");
    assert_eq!(
        diagnostics.matches("warning[type/maybe-not-a-map]").count(),
        1,
        "{diagnostics}"
    );
}

#[test]
fn run_reports_unrequired_remote_macro_during_source_production() {
    let source_path = ScratchPath::new("fz2_remote_macro_without_require", ".fz");
    write(
        &source_path,
        r#"
defmodule Helpers do
  def double(x), do: x * 2

  defmacro twice(x) do
    quote do: double(unquote(x))
  end
end

defmodule App do
  def run(), do: Helpers.twice(21)
end

def main(), do: App.run()
"#,
    )
    .expect("write missing require fixture");

    let out = run_fz2_without_color(&[OsStr::new("run"), source_path.as_os_str()]);
    assert!(
        !out.status.success(),
        "fz2 run should reject unrequired remote macro; output={}",
        output_text(&out)
    );
    let text = output_text(&out);
    assert!(
        text.contains("macro/not-required") && text.contains("require Helpers"),
        "fz2 diagnostic should name the missing require; output={text}",
    );
    assert!(
        text.contains(&format!("--> {}:", source_path.display())),
        "fz2 diagnostic should locate the remote macro call; output={text}",
    );
    assert!(
        text.contains("Helpers.twice(21)"),
        "fz2 diagnostic should show the offending source; output={text}"
    );
    assert!(
        !text.contains("\x1b["),
        "NO_COLOR must disable ANSI escapes; output={text}"
    );
}

#[test]
fn runtime_demand_order_fixtures_cross_every_cli_execution_boundary() {
    for target in TARGET_FIXTURES {
        let fixture = target.source;
        let expected = fixture_expected_stdout(target.golden);
        for mode in ["interp", "run"] {
            let telemetry = (mode == "run" && target.mainline_runtime_demand_door == ObservationDoor::Run)
                .then(|| ScratchPath::new("fz2_native_demand_work", ".jsonl"));
            let mut args = Vec::new();
            if let Some(telemetry) = &telemetry {
                args.extend([OsStr::new("--log-telemetry"), telemetry.as_os_str()]);
            }
            args.extend([OsStr::new(mode), OsStr::new(fixture)]);
            let out = run_fz2(&args);
            assert_successful_stdout(&out, &expected, &format!("fz2 {mode} {fixture}"));
            if let Some(telemetry) = telemetry {
                let bytes = std::fs::read(&telemetry)
                    .unwrap_or_else(|error| panic!("fz2 run {fixture}: read native demand trace: {error}"));
                let report = CausalReport::derive(&parse_public_trace(&bytes));
                let walks = report.formula_totals().runtime_demand_evaluations;
                assert_eq!(
                    walks, target.runtime_demand_walks,
                    "{fixture}: native demand body walks"
                );
                assert!(
                    walks < target.mainline_runtime_demand_walks,
                    "{fixture}: native work must beat the native mainline budget"
                );
            }
        }
        let out_bin = ScratchPath::new("fz2_runtime_demand_order", ".bin");
        let build = run_fz2(&[
            OsStr::new("build"),
            OsStr::new(fixture),
            OsStr::new("-o"),
            out_bin.as_os_str(),
        ]);
        assert_successful_stdout(&build, "", &format!("fz2 build {fixture}"));
        let run = Command::new(&out_bin)
            .output()
            .unwrap_or_else(|error| panic!("run built binary for {fixture}: {error}"));
        assert_successful_stdout(&run, &expected, &format!("built {fixture}"));
    }
}

#[test]
fn build_executes_map_struct_bitstring_and_enum_halt_fixtures() {
    for fixture in [
        "fixtures/01545_map_three_path_parity.fz",
        "fixtures/01445_defstruct_runtime.fz",
        "fixtures/01643_utf8_smart_constructor.fz",
    ] {
        let expected = fixture_expected_stdout(fixture);
        let out_bin = ScratchPath::new("fz2_fixture_build", ".bin");
        let build = run_fz2(&[
            OsStr::new("build"),
            OsStr::new(fixture),
            OsStr::new("-o"),
            out_bin.as_os_str(),
        ]);
        assert!(
            build.status.success(),
            "fz2 build {fixture} should succeed; stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&out_bin)
            .output()
            .unwrap_or_else(|error| panic!("run built binary for {fixture}: {error}"));
        assert_successful_stdout(&run, &expected, &format!("fz2 build/run {fixture}"));
    }
}

/// fz-bdk: a runtime fault must exit nonzero and name its reason on every
/// native path. The dispatch miss is dynamically-arising (which atom `pick`
/// returns depends on execution), so no compile-time diagnostic can close it;
/// the decision raises FunctionClauseError -- and the process-exit boundary
/// must report it instead of unifying failure with normal completion (exit 0,
/// silent).
#[test]
fn run_and_built_binary_report_runtime_dispatch_faults() {
    let source = "def pick(0), do: :first\n\
                  def pick(_), do: :third\n\n\
                  def handle(:first), do: 1\n\
                  def handle(:second), do: 2\n\n\
                  def main() do\n  dbg(1)\n  dbg(handle(pick(5)))\n  dbg(2)\nend\n";
    let src_path = ScratchPath::new("fz2_runtime_fault", ".fz");
    write(&src_path, source).expect("write runtime-fault source");

    let run = run_fz2_without_color(&[OsStr::new("run"), src_path.as_os_str()]);
    let run_stdout = String::from_utf8_lossy(&run.stdout);
    let run_stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        !run.status.success(),
        "fz2 run must exit nonzero on a runtime fault; stdout={run_stdout:?} stderr={run_stderr:?}"
    );
    assert!(
        run_stdout.contains('1') && !run_stdout.contains('2'),
        "side effects up to the trap survive, nothing after it: {run_stdout:?}"
    );
    assert!(
        run_stderr.contains("** (FunctionClauseError) no function clause matching in handle/1"),
        "the fault reason must reach stderr: {run_stderr:?}"
    );

    let out_bin = ScratchPath::new("fz2_runtime_fault_build", ".bin");
    let build = run_fz2(&[
        OsStr::new("build"),
        src_path.as_os_str(),
        OsStr::new("-o"),
        out_bin.as_os_str(),
    ]);
    assert!(
        build.status.success(),
        "fz2 build should compile the runtime-fault program (the fault is dynamic); stderr={:?}",
        String::from_utf8_lossy(&build.stderr)
    );
    let built = Command::new(&out_bin).output().expect("run built runtime-fault binary");
    let built_stdout = String::from_utf8_lossy(&built.stdout);
    let built_stderr = String::from_utf8_lossy(&built.stderr);
    assert!(
        !built.status.success(),
        "the built binary must exit nonzero on a runtime fault; stdout={built_stdout:?} stderr={built_stderr:?}"
    );
    assert!(
        built_stdout.contains('1') && !built_stdout.contains('2'),
        "side effects up to the trap survive, nothing after it: {built_stdout:?}"
    );
    assert!(
        built_stderr.contains("** (FunctionClauseError) no function clause matching in handle/1"),
        "the fault reason must reach the built binary's stderr: {built_stderr:?}"
    );
}

/// Arithmetic is total at the foreign boundary; the single Kernel policy
/// helper turns its status lane into the loud `ArithmeticError`.  Each invocation is a child process so that this intentionally
/// fatal policy is proven without taking down the test harness.  The result is
/// deliberately unused: DCE must not erase a failed checked operation.
#[test]
fn interp_run_and_built_binary_report_unused_arithmetic_failure() {
    let source = "def main() do\n  dbg(:before)\n  div(1, 0)\n  dbg(:after)\nend\n";
    let src_path = ScratchPath::new("fz2_badarith", ".fz");
    write(&src_path, source).expect("write arithmetic-failure source");

    for command in ["interp", "run"] {
        let output = run_fz2_without_color(&[OsStr::new(command), src_path.as_os_str()]);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "fz2 {command} must exit nonzero after bad arithmetic; stdout={stdout:?} stderr={stderr:?}"
        );
        assert!(
            stdout.contains(":before") && !stdout.contains(":after"),
            "fz2 {command} must not continue after the arithmetic helper panics: {stdout:?}"
        );
        assert!(
            stderr.contains("** (ArithmeticError) bad argument in arithmetic expression"),
            "fz2 {command} must report the Kernel arithmetic reason: {stderr:?}"
        );
    }

    let out_bin = ScratchPath::new("fz2_badarith_build", ".bin");
    let build = run_fz2(&[
        OsStr::new("build"),
        src_path.as_os_str(),
        OsStr::new("-o"),
        out_bin.as_os_str(),
    ]);
    assert!(
        build.status.success(),
        "fz2 build should compile dynamic arithmetic failure; stderr={:?}",
        String::from_utf8_lossy(&build.stderr)
    );
    let output = Command::new(&out_bin)
        .output()
        .expect("run built arithmetic-failure binary");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "built arithmetic-failure binary must exit nonzero; stdout={stdout:?} stderr={stderr:?}"
    );
    assert!(
        stdout.contains(":before") && !stdout.contains(":after"),
        "built binary must not continue after arithmetic failure: {stdout:?}"
    );
    assert!(
        stderr.contains("** (ArithmeticError) bad argument in arithmetic expression"),
        "built binary must report the Kernel arithmetic reason: {stderr:?}"
    );
}

#[test]
fn native_enum_take_drop_split_preserves_tuple_accumulator_lists() {
    let fixture = "fixtures/00420_enum_take_drop_split.fz";
    let expected = fixture_expected_stdout(fixture);
    let run = run_fz2(&[OsStr::new("run"), OsStr::new(fixture)]);
    assert_successful_stdout(&run, &expected, &format!("fz2 run {fixture}"));

    let out_bin = ScratchPath::new("fz2_enum_take_drop_split_build", ".bin");
    let build = run_fz2(&[
        OsStr::new("build"),
        OsStr::new(fixture),
        OsStr::new("-o"),
        out_bin.as_os_str(),
    ]);
    assert!(
        build.status.success(),
        "fz2 build {fixture} should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let built = Command::new(&out_bin)
        .output()
        .unwrap_or_else(|error| panic!("run built binary for {fixture}: {error}"));
    assert_successful_stdout(&built, &expected, &format!("fz2 build/run {fixture}"));
}

#[test]
fn native_enum_take_positive_single_call_survives_reduction_yield() {
    let source_path = ScratchPath::new("fz2_enum_take_positive_single", ".fz");
    write(
        &source_path,
        "def main() do\n  xs = [1, 2, 3, 4, 5]\n  dbg(Enum.take(xs, 3))\nend\n",
    )
    .unwrap_or_else(|error| panic!("write {}: {error}", source_path.display()));

    let out = run_fz2(&[OsStr::new("run"), source_path.as_os_str()]);
    assert_successful_stdout(&out, "[1, 2, 3]\n", "fz2 run minimal positive Enum.take fixture");
}

#[test]
fn native_enum_every_functions_reject_negative_intervals_consistently() {
    for (name, arity, expression) in [
        ("map_every", 3, "Enum.map_every([1, 2, 3], -1, fn (value) -> value end)"),
        ("take_every", 2, "Enum.take_every([1, 2, 3], -1)"),
        ("drop_every", 2, "Enum.drop_every([1, 2, 3], -1)"),
    ] {
        let source_path = ScratchPath::new(&format!("fz2_enum_{name}_negative"), ".fz");
        write(&source_path, format!("def main(), do: {expression}\n"))
            .unwrap_or_else(|error| panic!("write {}: {error}", source_path.display()));

        let out = run_fz2(&[OsStr::new("run"), source_path.as_os_str()]);
        assert!(
            !out.status.success(),
            "Enum.{name} should reject a negative interval; output={}",
            output_text(&out)
        );
        assert!(out.stdout.is_empty(), "Enum.{name} should not write stdout");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!("** (FunctionClauseError) no function clause matching in Enum.{name}/{arity}\n"),
            "Enum.{name} should fail as Elixir's guard on the interval does"
        );
    }
}

#[test]
fn run_and_interp_execute_case_and_with_fixtures() {
    let fixture = "fixtures/01427_case_with_total.fz";
    let expected = fixture_expected_stdout(fixture);
    for command in ["run", "interp"] {
        let out = run_fz2(&[OsStr::new(command), OsStr::new(fixture)]);
        assert_successful_stdout(&out, &expected, &format!("fz2 {command} {fixture}"));
    }
}

#[test]
fn build_executes_case_and_with_fixtures() {
    let fixture = "fixtures/01427_case_with_total.fz";
    let expected = fixture_expected_stdout(fixture);
    let out_bin = ScratchPath::new("fz2_control_fixture_build", ".bin");
    let build = run_fz2(&[
        OsStr::new("build"),
        OsStr::new(fixture),
        OsStr::new("-o"),
        out_bin.as_os_str(),
    ]);
    assert!(
        build.status.success(),
        "fz2 build {fixture} should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&out_bin)
        .output()
        .unwrap_or_else(|error| panic!("run built binary for {fixture}: {error}"));
    assert_successful_stdout(&run, &expected, &format!("fz2 build/run {fixture}"));
}

#[test]
fn run_and_interp_execute_receive_fixtures() {
    for fixture in [
        "fixtures/01439_concurrency_ping_pong.fz",
        "fixtures/00247_selective_refs_stress.fz",
        "fixtures/01585_receive_float_pattern.fz",
    ] {
        let expected = fixture_expected_stdout(fixture);
        for command in ["run", "interp"] {
            let out = run_fz2(&[OsStr::new(command), OsStr::new(fixture)]);
            assert_successful_stdout(&out, &expected, &format!("fz2 {command} {fixture}"));
        }
    }
}

#[test]
fn build_executes_receive_fixtures() {
    for fixture in [
        "fixtures/01439_concurrency_ping_pong.fz",
        "fixtures/00247_selective_refs_stress.fz",
        "fixtures/01585_receive_float_pattern.fz",
    ] {
        let expected = fixture_expected_stdout(fixture);
        let out_bin = ScratchPath::new("fz2_receive_fixture_build", ".bin");
        let build = run_fz2(&[
            OsStr::new("build"),
            OsStr::new(fixture),
            OsStr::new("-o"),
            out_bin.as_os_str(),
        ]);
        assert!(
            build.status.success(),
            "fz2 build {fixture} should succeed; stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&out_bin)
            .output()
            .unwrap_or_else(|error| panic!("run built binary for {fixture}: {error}"));
        assert_successful_stdout(&run, &expected, &format!("fz2 build/run {fixture}"));
    }
}

#[test]
fn run_interp_and_build_execute_cond_source() {
    let source_path = ScratchPath::new("fz2_cond", ".fz");
    write(
        &source_path,
        r#"
def main() do
  cond do
    false -> dbg(:bad)
    2 + 2 == 4 -> dbg(:ok)
  end
end
"#,
    )
    .expect("write cond fixture");

    for command in ["run", "interp"] {
        let out = run_fz2(&[OsStr::new(command), source_path.as_os_str()]);
        assert_successful_stdout(&out, ":ok\n", &format!("fz2 {command} cond source"));
    }

    let out_bin = ScratchPath::new("fz2_cond_build", ".bin");
    let build = run_fz2(&[
        OsStr::new("build"),
        source_path.as_os_str(),
        OsStr::new("-o"),
        out_bin.as_os_str(),
    ]);
    assert!(
        build.status.success(),
        "fz2 build cond source should succeed; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&out_bin).output().expect("run built cond binary");
    assert_successful_stdout(&run, ":ok\n", "fz2 build/run cond source");
}

/// fz-kdt.44: the drain arbiter's readiness step is on the public stream.
///
/// Settledness is transitive — a fact is final only when its whole upstream
/// cone is quiescent — and counting can never finalize a cycle, so at a drain
/// the arbiter discharges the standing settled questions and publishes the
/// resulting settled-bit flips as `work_graph.quiesced`. That event is the
/// only graph movement with no job completion behind it. Without it the stream
/// would show a fact's `settled` bit changing between two `movements`
/// renderings with nothing on the log to explain it, and any evaluation woken
/// by such a flip would classify as uncaused.
///
/// fz-kdt.45 made `DeriveExecutableFacts(E)` a scheduler job whose direct fact
/// formula stands on settled `ActivationAnalyzed` facts.
/// Their finality flips therefore wake that exact producer. Product waits are
/// still polled by the pull driver; the newly live readiness cause comes from
/// this direct scheduler fact boundary, independent of how root analysis is
/// ignited.
///
/// Mutually recursive executable effect formulas settle as one group.
/// The traversal releases the parked group members from the current memo
/// without issuing more requests.
#[test]
fn the_drain_arbiter_publishes_readiness_only_movement_and_attributes_every_evaluation() {
    let fixture = "fixtures/01817_enum_reduce_over_a_range_takes_an_operator_function_reference_as_its_reducer.fz";
    let telemetry_path = ScratchPath::new("fz2_quiesced", ".jsonl");
    let out = run_fz2(&[
        OsStr::new("--log-telemetry"),
        telemetry_path.as_os_str(),
        OsStr::new("interp"),
        OsStr::new(fixture),
    ]);
    assert_successful_stdout(&out, &fixture_expected_stdout(fixture), fixture);

    let log = std::fs::read(&telemetry_path).expect("read public telemetry log");
    let events = parse_public_trace(&log);
    let quiesced: Vec<_> = events
        .iter()
        .filter(|ev| {
            ev.name
                .iter()
                .map(String::as_str)
                .eq(["fz", "compiler2", "work_graph", "quiesced"])
        })
        .collect();
    assert_eq!(
        quiesced.len(),
        4,
        "{fixture}: every ordinary helper co-output shares the same readiness arbiter"
    );

    let mut wakes = Vec::new();
    let mut readiness_changes = BTreeMap::new();
    for event in &quiesced {
        let step = event.metadata.get("step").expect("a quiesced event carries its step");
        for change in step.get("changed").and_then(|c| c.as_array()).into_iter().flatten() {
            assert_eq!(
                change.get("old_revision"),
                change.get("new_revision"),
                "the arbiter moves readiness only; no cell value changes"
            );
            assert_ne!(
                change.get("old_settled"),
                change.get("new_settled"),
                "every entry in a quiesced step's changed array must be a settled-bit flip; \
                the array carries only the arbiter's own flips by construction (subscriber \
                 dirtying travels via movements), so this pins the flip shape"
            );
            let kind = change
                .get("kind")
                .and_then(serde_json::Value::as_str)
                .expect("every readiness change names its fact kind");
            *readiness_changes.entry(kind).or_insert(0) += 1;
        }
        wakes.extend(step.get("wakes").and_then(|w| w.as_array()).into_iter().flatten());
    }
    assert_eq!(
        readiness_changes,
        BTreeMap::from([
            // What a program can raise is final only once every body of that program has been
            // analysed, so the bottom handler and the banner it calls settle here, with the
            // facts they read: the modules a value can name, and what each program raises.
            ("Activation", 27),
            ("ActivationAnalyzed", 32),
            ("ActivationInputs", 28),
            ("IncomingInputSlot", 47),
            ("NameableModules", 1),
            // Each program settles what it can raise: the fixture's program, and the program of a
            // macro that raises.
            ("Raisable", 2),
            ("ReturnReceivers", 20),
            ("ReturnType", 32),
            ("RuntimeDemand", 19),
            ("RuntimeDemandInput", 15),
            ("RuntimeDemandInputs", 19),
        ]),
        "ordinary generic helper co-outputs publish every exact readiness transition without changing values"
    );

    let mut wake_causes = BTreeSet::new();
    let mut wake_admissions = BTreeMap::new();
    for wake in &wakes {
        let cause = wake.get("cause").expect("a readiness wake names its cause");
        let cause_kind = cause
            .get("kind")
            .and_then(serde_json::Value::as_str)
            .expect("a readiness wake names its fact kind");
        let job = wake.get("job").expect("a readiness wake names its job");
        assert_eq!(
            cause.get("use").and_then(serde_json::Value::as_str),
            Some("settled"),
            "the direct producer must wait for settled semantic facts: {wake:?}"
        );
        let producer = match cause_kind {
            "ActivationAnalyzed" => "DeriveExecutableFacts",
            "RuntimeDemand" => "DeriveMaterializedExecutable",
            other => panic!("unexpected quiescence cause {other}"),
        };
        assert_eq!(job["kind"], producer, "the settled input wakes its exact producer");
        assert_eq!(
            job.get("need").and_then(serde_json::Value::as_str),
            Some("value"),
            "this census derives value-needed executable facts: {wake:?}"
        );
        for field in ["root_id", "function_id", "arrow"] {
            let cause_component = cause
                .get(field)
                .and_then(serde_json::Value::as_u64)
                .unwrap_or_else(|| panic!("the cause must name its activation {field}: {wake:?}"));
            let job_component = job
                .get(field)
                .and_then(serde_json::Value::as_u64)
                .unwrap_or_else(|| panic!("the producer must name its activation {field}: {wake:?}"));
            assert_eq!(
                cause_component, job_component,
                "the semantic fact must wake its exact executable producer: {wake:?}"
            );
        }
        let cause_fields = cause
            .as_object()
            .expect("a readiness cause is an object")
            .keys()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        let mut fields = BTreeSet::from(["arrow", "function_id", "kind", "root_id", "use"]);
        if cause_kind == "RuntimeDemand" {
            fields.insert("need");
            assert_eq!(cause["need"], job["need"]);
        }
        assert_eq!(cause_fields, fields, "each fact carries its full identity: {wake:?}");
        assert_eq!(
            job.as_object()
                .expect("a readiness job is an object")
                .keys()
                .map(String::as_str)
                .collect::<BTreeSet<_>>(),
            BTreeSet::from(["arrow", "function_id", "kind", "need", "root_id"]),
            "the woken producer carries its full executable identity: {wake:?}"
        );
        assert_eq!(
            wake.get("shift").and_then(serde_json::Value::as_bool),
            Some(false),
            "readiness alone is not a content shift: {wake:?}"
        );
        wake_causes.insert(cause_kind);
        let admission = wake
            .get("admission")
            .and_then(serde_json::Value::as_str)
            .expect("a readiness wake names its admission");
        *wake_admissions.entry(admission).or_insert(0) += 1;
    }
    assert_eq!(
        wake_causes,
        // Settled analysis wakes executable-fact producers. Settled runtime
        // demand wakes materialization for the same executable.
        BTreeSet::from(["ActivationAnalyzed", "RuntimeDemand"]),
        "{fixture}: callsite co-outputs must settle with their analysis, without another producer wake"
    );
    assert_eq!(
        wake_admissions,
        // The recursive helper declares_message?/1 and the entry function
        // both have a facts producer waiting when their analysis settles, and
        // a materialization waiting when their runtime demand settles.
        BTreeMap::from([("started", 4)]),
        "{fixture}: direct-fact readiness wake accounting includes ordinary helpers"
    );

    let report = CausalReport::derive(&events);
    let executable_fact_readiness = report
        .formulas
        .iter()
        .filter(|(formula, _)| formula.contains("\"kind\":\"DeriveExecutableFacts\""))
        .map(|(_, work)| work.readiness_caused)
        .sum::<u64>();
    let formula_totals = report.formula_totals();
    assert_eq!(
        executable_fact_readiness, 0,
        "both wakes start the producer for the first time, so neither repeats an evaluation"
    );
    assert_eq!(
        executable_fact_readiness, formula_totals.readiness_caused,
        "all readiness-caused work in this fixture comes from the direct executable-fact boundary"
    );
    // `CheckSubmissions` is one formula, evaluated once.
    // main can decide how to build the tuple from reduce's analysis.
    // It never blocks on reduce's executable facts or wakes to read them.
    // Each of the 32 executables is materialized once, a first evaluation that
    // changes its output.
    assert_eq!(
        formula_totals,
        FormulaWork {
            evaluations: 660,
            runtime_demand_evaluations: 59,
            initial: 527,
            content_caused: 131,
            readiness_caused: 0,
            concluded_caused: 2,
            submission_caused: 0,
            uncaused: 0,
            changed_outputs: 610,
            unchanged_outputs: 50,
            already_pending: 3,
            blocked_completions: 123,
        },
        "{fixture}: the reactive RuntimeDemand formula work or its causal classification moved"
    );
    // Work (`ran`) is pinned apart from churn (`already_pending`, `reparked`):
    // a request that finds its job queued, or a started job the pop gate parks
    // again, moves a churn count and never a run.
    let ledger = report.sessions.ledger;
    let by_reason = |tally: fz::compiler2::WorkStartTally| {
        fz::compiler2::WorkStartReason::TELEMETRY_ORDER
            .into_iter()
            .map(|reason| (reason.name(), tally[reason]))
            .filter(|(_, count)| *count > 0)
            .collect::<BTreeMap<_, _>>()
    };
    // Runtime demand asks for reduce's facts through its gate. The facts
    // wake demand, so neither job needs a blocked-waiter expansion.
    // The entry's facts start on the wake from its settled analysis.
    // The program waits for `CheckSubmissions`, whose gate asks for the
    // source's own check and whose start is that check's wake.
    assert_eq!(
        by_reason(ledger.ran),
        BTreeMap::from([
            ("blocked_waiter_expansion", 74),
            ("changed_revision_wake", 400),
            ("gate_expansion", 185),
            ("ignition", 1),
        ]),
        "{fixture}: the jobs run, by the reason that queued each"
    );
    assert_eq!(
        by_reason(ledger.already_pending),
        BTreeMap::from([
            ("activation_published", 23),
            ("blocked_waiter_expansion", 21),
            ("changed_revision_wake", 3),
            ("gate_expansion", 9),
        ]),
        "{fixture}: requests that found their job already queued"
    );
    // When main wakes on its lowered body, it can still need a module.
    // That one start counts as both a revision repark and a gate park.
    // It never runs.
    assert_eq!(
        by_reason(ledger.reparked),
        BTreeMap::from([("changed_revision_wake", 43)]),
        "{fixture}: started jobs the pop gate parked again without running"
    );
    let parked_by_cause = fz_engine::ParkCause::TELEMETRY_ORDER
        .into_iter()
        .map(|cause| (cause.name(), ledger.parked[cause]))
        .filter(|(_, count)| *count > 0)
        .collect::<BTreeMap<_, _>>();
    assert_eq!(
        parked_by_cause,
        BTreeMap::from([("gate", 41), ("standing_wait", 2)]),
        "{fixture}: the same parked jobs, by why the pop gate parked each"
    );
    for reason in fz::compiler2::WorkStartReason::TELEMETRY_ORDER {
        assert_eq!(
            ledger.started[reason],
            ledger.ran[reason] + ledger.reparked[reason] + ledger.retracted[reason],
            "{fixture}: every started job ran, was parked again or was taken off the agenda ({})",
            reason.name()
        );
    }
    let wake_records = |event_name: &str, path: &[&str]| {
        events
            .iter()
            .filter(|ev| ev.name.last().map(String::as_str) == Some(event_name))
            .filter_map(|ev| path.iter().try_fold(&ev.metadata, |node, key| node.get(key)))
            .map(|node| node.get("wakes").and_then(|w| w.as_array()).map_or(0, Vec::len))
            .sum::<usize>()
    };
    assert_eq!(
        (
            wake_records("applied", &["completion"]),
            wake_records("dependencies_moved", &["step"])
        ),
        (439, 4),
        "{fixture}: wake records of the completions, and of the external changes between them"
    );
    assert_eq!(
        ledger.requested(fz_engine::WorkStart::ChangedRevisionWake),
        447,
        "{fixture}: every wake record is one request at the door"
    );
    let products = report.product_totals();
    let effect_cache_hits = sum_reporting_counts(
        report
            .products
            .iter()
            .filter(|(product, work)| product.kind() == Some("executable_effects") && work.cache_hits > 0)
            .map(|(product, work)| (product.canonical_identity(&report.canon), work.cache_hits)),
    );
    let mut effect_group_sizes = report
        .recursive_groups
        .values()
        .filter(|members| {
            members
                .iter()
                .any(|product| product.kind() == Some("executable_effects"))
        })
        .map(Vec::len)
        .collect::<Vec<_>>();
    effect_group_sizes.sort_unstable();
    assert_eq!(
        effect_group_sizes,
        [1, 2],
        "{fixture}: the mutually recursive effects settle together"
    );
    assert!(
        effect_cache_hits.is_empty(),
        "{fixture}: parked effect members release without more pulls: {effect_cache_hits:?}"
    );
    assert_eq!(
        (
            products.settlements,
            products.distinct_generations,
            products.changed,
            products.unchanged,
            products.cache_hits,
            products.displacements,
            products.retractions,
            products.repeated_evaluations,
        ),
        // Every settled product here is a fresh, changed generation. The
        // generic result/status boundary and each node's reach (one product per
        // function or executable a reach question touches) are among them.
        // No settled product is displaced; each retraction is a pending
        // formula the memo dropped when something it waited on or read moved.
        // No pending product is run again to the waits it already recorded.
        (128, 128, 128, 0, 0, 0, 108, 0),
        "{fixture}: reactive product settlement work includes ordinary helper products"
    );
    assert!(
        report.uncaused.is_empty(),
        "every evaluation must still name a moved input; first unattributed: {:?}",
        report.uncaused.first()
    );
    assert!(
        report.readiness_without_settled_wake.is_empty(),
        "a readiness cause is only claimable where a Settled wake carried it"
    );
}

/// A stalled compile's error message is the same text on every run (fz-kdt.109).
///
/// A program that cannot settle reports its standing waits, and that list used
/// to come out of a `HashMap` in iteration order — a per-process `RandomState`
/// artifact, so one binary printed a different message run to run (five runs of
/// this fixture produced four distinct stderr renderings, and 90 of the 577
/// fixtures stall). That makes the message unreadable as a comparand: a sweep
/// cannot tell a real diagnostic movement from reshuffled text. Separate
/// processes are the honest probe — each gets its own hash seed.
///
/// The rendered stall is the same specific diagnostic the push drive reports
/// for an unresolved fact — here, `main/0` never being defined — not a dump
/// of the standing waits themselves; the determinism this test pins comes
/// from `World::unresolved_waits` sorting before either drive reads it.
#[test]
fn fz2_stall_diagnostic_is_byte_identical_across_runs() {
    let fixture = OsStr::new("fixtures2/00050_empty.fz");
    let args = [OsStr::new("interp"), fixture];
    let renderings = (0..3)
        .map(|_| {
            let output = run_fz2_without_color(&args);
            String::from_utf8(output.stderr).expect("fz2 stderr is utf-8")
        })
        .collect::<Vec<_>>();

    assert!(
        renderings[0].contains("error[resolve/unknown-function]: function `main/0` is not defined"),
        "the fixture must still reach the stall diagnostic for this pin to mean anything, got: {}",
        renderings[0]
    );
    for (run, rendering) in renderings.iter().enumerate().skip(1) {
        assert_eq!(
            rendering, &renderings[0],
            "run {run} rendered the same stall differently than run 0"
        );
    }
}

/// Nothing unused creates work: `Kernel`'s `+`, `-` and `==` macro-expand a
/// typed clause per operand-type combination, but a clause no caller reaches
/// is never even `DefineFunction`'d. This fixture's own two integers only
/// ever reach `fz_op_add_ii`, `fz_op_sub_ii` and `fz_op_eq_ii`, so the other
/// nine typed clauses -- `fz_op_add_if`, `fz_op_add_ff`, `fz_op_sub_if`,
/// `fz_op_sub_fi`, `fz_op_sub_ff`, `fz_op_eq_ff`, `fz_op_eq_if`, `fz_op_eq_fi`,
/// and the `any`/`any` catch-all `fz_op_eq` -- are never defined, so nothing
/// ever demands their `EntryDispatch` either: the two counts collapse to the
/// one population of functions this fixture actually calls. An extern's wire
/// ABI comes from its `FunctionContract`, not a compiled dispatch plan.
#[test]
fn tail_recursion_plans_one_entry_dispatch_per_compiled_function() {
    let output = run_fz2(&[
        OsStr::new("--emit=stats"),
        OsStr::new("interp"),
        OsStr::new("fixtures/01627_tail_recursion.fz"),
    ]);
    assert!(
        output.status.success(),
        "the fixture must run for its stats to mean anything; stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stats = String::from_utf8(output.stderr).expect("fz2 stderr is utf-8");
    let counter = |name: &str| {
        stats
            .lines()
            .find_map(|line| line.trim().strip_prefix(name))
            .and_then(|count| count.trim().parse::<u64>().ok())
            .unwrap_or_else(|| panic!("the stats summary must count {name}; got:\n{stats}"))
    };
    let functions = counter("fz.compiler2.function.defined");
    assert_eq!(functions, 29, "the fixture compiles its known function population");
    assert_eq!(
        counter("fz.compiler2.entry_dispatch.defined"),
        29,
        "every called function plans its own entry dispatch",
    );
}

/// `byte_size` and `bit_size` of a binary are computed in place: the compiled
/// code reads the header word and declares no import of the runtime's extent
/// functions. The dump still names the functions that wrap each extern, so the
/// check is on the import (`fn0 = <symbol>`), which is how an import prints.
#[test]
fn byte_size_and_bit_size_of_a_proven_binary_import_no_runtime_function() {
    let source_path = ScratchPath::new("fz2_size_rows", ".fz");
    let clif_path = ScratchPath::new("fz2_size_rows", ".clif");
    write(
        &source_path,
        "def size(b) when is_binary(b), do: byte_size(b) + bit_size(b)\n\
         def main() do\n  dbg(size(\"hello\"))\n  dbg(size(<<1, 2, 3, 4>>))\n  nil\nend\n",
    )
    .expect("write size fixture");
    let spec = format!("clif={}", clif_path.display());
    let out = run_fz2(&[
        OsStr::new("run"),
        OsStr::new("--dump"),
        OsStr::new(&spec),
        source_path.as_os_str(),
    ]);
    assert!(
        out.status.success(),
        "the program must run; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
    assert!(
        clif.contains("; fn main__e"),
        "the dump must contain `main`'s code, where `size` and the externs under it are copied, or this test observes nothing"
    );
    for symbol in ["fz_bitstring_byte_extent", "fz_bitstring_bit_extent"] {
        let import = format!("= {symbol}\n");
        assert!(!clif.contains(&import), "compiled code imports `{symbol}`");
    }
}

/// A 4-byte field at a byte boundary is copied in place: the compiled code
/// places the new binary itself and imports neither the runtime's field reader
/// nor its bounds check. The slice function it keeps is the call for a window it
/// does not copy (the whole source, or one that is off a byte boundary), and
/// the placement's room function is the call for a heap that is out of room.
#[test]
fn a_proven_four_byte_aligned_field_calls_no_field_reader() {
    let source_path = ScratchPath::new("fz2_slice_row", ".fz");
    let clif_path = ScratchPath::new("fz2_slice_row", ".clif");
    write(
        &source_path,
        "def part(b) when is_binary(b) do\n\
         \x20 <<_::binary-size(3), field::binary-size(4), _::binary>> = b\n\
         \x20 field\nend\n\
         def main() do\n  dbg(part(\"abcdefghij\"))\n  dbg(part(<<1, 2, 3, 4, 5, 6, 7, 8, 9>>))\n  nil\nend\n",
    )
    .expect("write slice fixture");
    let spec = format!("clif={}", clif_path.display());
    let out = run_fz2(&[
        OsStr::new("run"),
        OsStr::new("--dump"),
        OsStr::new(&spec),
        source_path.as_os_str(),
    ]);
    assert!(
        out.status.success(),
        "the program must run; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
    for symbol in ["fz_bs_read_binary_ref", "fz_bs_field_end"] {
        let import = format!("= {symbol}\n");
        assert!(!clif.contains(&import), "compiled code imports `{symbol}`");
    }
    for symbol in ["fz_bs_slice_ref", "fz_heap_room"] {
        let import = format!("= {symbol}\n");
        assert!(
            clif.contains(&import),
            "the dump must import `{symbol}` for the cold path, or this test observes nothing"
        );
    }
}

/// A construction whose every field is a whole number of bytes (`<<a::8, b::16,
/// c::binary>>`) is built in place: the compiled code adds up the length, places
/// the result, stores the integers and copies the binary, and never calls the
/// runtime's builder. The room function is the call for a heap that is out of
/// room, and the unfilled-binary function is the call for a result too large to
/// place inline.
#[test]
fn a_byte_aligned_construction_calls_no_builder() {
    let source_path = ScratchPath::new("fz2_construction_row", ".fz");
    let clif_path = ScratchPath::new("fz2_construction_row", ".clif");
    write(
        &source_path,
        "def build(a, b, c) when is_integer(a) and is_integer(b) and is_binary(c),\n\
         \x20 do: <<a::8, b::16, c::binary>>\n\
         def main() do\n  dbg(build(1, 2, \"abc\"))\n  dbg(build(3, 4, <<5, 6>>))\n  nil\nend\n",
    )
    .expect("write construction fixture");
    let spec = format!("clif={}", clif_path.display());
    let out = run_fz2(&[
        OsStr::new("run"),
        OsStr::new("--dump"),
        OsStr::new(&spec),
        source_path.as_os_str(),
    ]);
    assert!(
        out.status.success(),
        "the program must run; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
    assert!(!clif.contains("= fz_bs_build\n"), "compiled code imports `fz_bs_build`");
    for symbol in ["fz_heap_room", "fz_bs_alloc_unfilled", "memcpy"] {
        let import = format!("= {symbol}\n");
        assert!(
            clif.contains(&import),
            "the dump must import `{symbol}`, or this test observes nothing"
        );
    }
}

/// A construction that starts with an unsized binary is an append. Only the
/// runtime extends a view in place, so the compiled code tests the leading
/// binary's kind: a view, or a total too large to place inline, calls the
/// runtime to extend it (`fz_bs_append_unfilled`), and a small inline binary is
/// copied inline, as in any other construction. The same segments in another
/// order never ask the runtime.
#[test]
fn a_construction_that_starts_with_an_unsized_binary_asks_the_runtime_to_extend_a_view() {
    let imports = |body: &str| {
        let source_path = ScratchPath::new("fz2_append_row", ".fz");
        let clif_path = ScratchPath::new("fz2_append_row", ".clif");
        write(
            &source_path,
            format!(
                "def build(a, b, c) when is_integer(a) and is_integer(b) and is_binary(c),\n  do: {body}\n\
                 def main(), do: build(1, 2, \"abc\")\n"
            ),
        )
        .expect("write construction program");
        let spec = format!("clif={}", clif_path.display());
        let out = run_fz2(&[
            OsStr::new("run"),
            OsStr::new("--dump"),
            OsStr::new(&spec),
            source_path.as_os_str(),
        ]);
        assert!(out.status.success(), "{body}: {}", output_text(&out));
        let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
        let build = clif_functions_of(&clif, "__entry__");
        let imports = |symbol: &str| build.contains(&format!("= {symbol}\n"));
        (imports("fz_bs_append_unfilled"), imports("fz_heap_room"))
    };
    assert_eq!(
        imports("<<c::binary, a::8, b::16>>"),
        (true, true),
        "an append is inline or extended"
    );
    assert_eq!(
        imports("<<a::8, b::16, c::binary>>"),
        (false, true),
        "an inline construction is only inline"
    );
}

/// A short literal in a construction is written by immediate stores, so an
/// append of 16 literal bytes calls `memcpy` for the leading binary alone,
/// where one of 17 bytes, or of a runtime binary, calls it for the right side
/// as well on each path that writes it.
#[test]
fn a_short_literal_in_an_append_is_stored_not_copied() {
    let memcpy_calls = |body: &str| {
        let source_path = ScratchPath::new("fz2_literal_row", ".fz");
        let clif_path = ScratchPath::new("fz2_literal_row", ".clif");
        write(
            &source_path,
            format!(
                "def build(a) when is_binary(a),\n  do: {body}\n\
                 def main() do\n  dbg(build(\"abc\"))\n  nil\nend\n"
            ),
        )
        .expect("write construction program");
        let spec = format!("clif={}", clif_path.display());
        let out = run_fz2(&[
            OsStr::new("run"),
            OsStr::new("--dump"),
            OsStr::new(&spec),
            source_path.as_os_str(),
        ]);
        assert!(out.status.success(), "{body}: {}", output_text(&out));
        let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
        // Each function numbers its own imports: `; fn4 = memcpy`.
        clif.split("\nfunction ")
            .filter_map(|function| {
                let import = function.lines().find_map(|line| line.strip_suffix(" = memcpy"))?;
                let callee = import.trim_start_matches(';').trim();
                Some(function.matches(&format!("call {callee}(")).count())
            })
            .sum::<usize>()
    };
    let stored = memcpy_calls("a <> \"0123456789abcdef\"");
    assert!(
        stored < memcpy_calls("a <> \"0123456789abcdefg\""),
        "17 bytes are copied"
    );
    assert!(stored < memcpy_calls("a <> a"), "a runtime binary is copied");
}

/// The code of every function of `function` in a clif dump, without the lines
/// that name them: its body and the resume points after its calls. A callee
/// small enough to be copied into its caller is part of the caller's code.
fn clif_functions_of(clif: &str, function: &str) -> String {
    let own = format!("\n{clif}")
        .split("\n; fn ")
        .filter(|code| code.starts_with(&format!("{function}__")))
        .map(|code| code.split_once('\n').expect("a function header").1.to_string())
        .collect::<Vec<_>>();
    assert!(!own.is_empty(), "the dump has `{function}`'s own code");
    own.join("\n")
}

/// The code of `function` in `program`'s clif dump.
fn clif_body_of(program: &str, function: &str) -> String {
    let source_path = ScratchPath::new("fz2_constant_construction", ".fz");
    let clif_path = ScratchPath::new("fz2_constant_construction", ".clif");
    write(&source_path, program).expect("write constant construction program");
    let spec = format!("clif={}", clif_path.display());
    let out = run_fz2(&[
        OsStr::new("run"),
        OsStr::new("--dump"),
        OsStr::new(&spec),
        source_path.as_os_str(),
    ]);
    assert!(out.status.success(), "{program}: {}", output_text(&out));
    let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
    clif_functions_of(&clif, function)
}

/// A construction whose fields are all constants is the literal binary it
/// spells: `<<65>>` and `"A"` compile to the same code, and so do the
/// concatenation of two literals and the literal of both. The code calls no
/// `fz_bs_*` function and places nothing.
#[test]
fn a_construction_of_constants_compiles_to_the_code_of_its_literal() {
    let program = |value: &str, name: &str| format!("def {name}(), do: {value}\ndef main(), do: {name}()\n");
    for (built, literal) in [
        ("<<65>>", "\"A\""),
        ("\"a\" <> \"b\"", "\"ab\""),
        ("<<1::3, 2::5>>", "<<34>>"),
        (
            "<<0x20ac::utf8, 1.5::float-32, \"x\", 7::16-little>>",
            "<<226, 130, 172, 63, 192, 0, 0, 120, 7, 0>>",
        ),
    ] {
        let built_code = clif_body_of(&program(built, "built"), "__entry__");
        assert_eq!(
            built_code,
            clif_body_of(&program(literal, "lit"), "__entry__"),
            "{built} is {literal}"
        );
        for forbidden in ["fz_bs_", "fz_heap_room", "memcpy"] {
            assert!(
                !built_code.contains(forbidden),
                "{built} calls `{forbidden}`:\n{built_code}"
            );
        }
    }
}

/// The eight comparisons of two proven binaries decide in place unless the
/// bytes must be read: the compiled code imports each row's own `fz_op_*_bb`
/// function for that one cold call, and neither the generic comparator nor a
/// boolean-atom round trip. `===` and `!==` import the `==` and `!=` functions.
/// Each import prints once, as `fn0 = <symbol>`, however many comparisons the
/// body holds.
#[test]
fn comparison_of_two_proven_binaries_calls_only_to_read_bytes() {
    let source_path = ScratchPath::new("fz2_binary_eq_rows", ".fz");
    let clif_path = ScratchPath::new("fz2_binary_eq_rows", ".clif");
    write(
        &source_path,
        "def same(a, b) when is_binary(a) and is_binary(b),\n\
         \x20 do: {a == b, a != b, a === b, a !== b, a < b, a <= b, a > b, a >= b}\n\
         def main() do\n  dbg(same(\"hello\", \"hellp\"))\n  dbg(same(<<1, 2>>, <<1, 2>>))\n  nil\nend\n",
    )
    .expect("write comparison fixture");
    let spec = format!("clif={}", clif_path.display());
    let out = run_fz2(&[
        OsStr::new("run"),
        OsStr::new("--dump"),
        OsStr::new(&spec),
        source_path.as_os_str(),
    ]);
    assert!(
        out.status.success(),
        "the program must run; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let clif = std::fs::read_to_string(&clif_path).expect("read the clif dump");
    let rows = ["eq", "neq", "lt", "lte", "gt", "gte"].map(|op| format!("fz_op_{op}_bb"));
    for symbol in &rows {
        assert!(
            clif.contains(&format!("= {symbol}\n")),
            "the bytes comparison `{symbol}` is a call in the dump"
        );
    }
    for symbol in [
        "fz_op_eq",
        "fz_op_neq",
        "fz_op_identical",
        "fz_op_not_identical",
        "fz_value_cmp_ref",
        "fz_value_cmp_cold",
        "fz_value_eq_widening_ref",
        "fz_value_eq_ref",
    ] {
        let import = format!("= {symbol}\n");
        assert!(!clif.contains(&import), "compiled code imports `{symbol}`");
    }
}

/// What one run of `source` on `command` places for binaries, as
/// `(object, allocs, bytes)` summed over the sites that place that object. An
/// inline bitstring is placed by compiled code or by the runtime, which is not
/// what a construction and `<>` are compared on, so its sites are summed; a
/// shared buffer and the views and refs on it are only the runtime's.
fn binary_allocations(source: &str, command: &str) -> BTreeMap<String, (u64, u64)> {
    let source_path = ScratchPath::new("fz2_append_sites", ".fz");
    let telemetry_path = ScratchPath::new("fz2_append_sites", ".jsonl");
    write(&source_path, source).expect("write growing-loop program");
    let out = run_fz2(&[
        OsStr::new("--log-telemetry"),
        telemetry_path.as_os_str(),
        OsStr::new(command),
        OsStr::new("--count"),
        OsStr::new("memory"),
        source_path.as_os_str(),
    ]);
    assert!(out.status.success(), "{command}: {}", output_text(&out));
    let log = read(&telemetry_path).expect("read telemetry log");
    let mut placed = BTreeMap::new();
    for event in parse_public_trace(&log)
        .iter()
        .filter(|event| event.name.join(".") == "fz.runtime.alloc_site")
    {
        let object = event.metadata["object"].as_str().expect("object").to_owned();
        if matches!(object.as_str(), "bitstring" | "binview" | "binref" | "shared_bin") {
            let total: &mut (u64, u64) = placed.entry(object).or_default();
            total.0 += event.metadata["allocs"].as_u64().expect("allocs");
            total.1 += event.metadata["bytes"].as_u64().expect("bytes");
        }
    }
    placed
}

/// A loop of 3000 steps that grows `acc` by the bytes `step` builds, where `x`
/// is a binary of `x_len` bytes.
fn growing_loop(step: &str, x_len: usize) -> String {
    format!(
        "defmodule Main do\n\
         \x20 def loop(0, acc, _x), do: acc\n\
         \x20 def loop(n, acc, x), do: loop(n - 1, {step}, x)\n\
         \x20 def main(), do: IO.inspect(byte_size(loop(3000, \"\", :binary.copy(\"y\", {x_len}))))\n\
         end\n\
         Main.main()\n"
    )
}

/// A construction whose first field is an unsized binary is an append to it:
/// a loop that grows `<<acc::binary, x::binary>>` or `<<acc::binary, byte>>`
/// places exactly the storage the same loop written with `<>` places, on every
/// path, instead of a new buffer holding the whole accumulator every step.
#[test]
fn a_growing_leading_binary_construction_allocates_what_concatenation_allocates() {
    for (construction, concatenation, x_len) in [
        ("<<acc::binary, x::binary>>", "acc <> x", 2),
        ("<<acc::binary, 121>>", "acc <> x", 1),
    ] {
        for command in ["run", "interp"] {
            assert_eq!(
                binary_allocations(&growing_loop(construction, x_len), command),
                binary_allocations(&growing_loop(concatenation, x_len), command),
                "{command}: `{construction}` places what `{concatenation}` places"
            );
        }
    }
}

/// Binary storage placed per step of a loop over `n` steps that builds `body`,
/// found by running it for two lengths so that the program's own set-up
/// cancels.
fn binary_allocations_per_step(body: &str, command: &str) -> u64 {
    let allocs = |steps: u64| {
        let source = format!(
            "defmodule Main do\n\
             \x20 def loop(0, _a, _b, _c, total), do: total\n\
             \x20 def loop(n, a, b, c, total) do\n\
             \x20   built = {body}\n\
             \x20   loop(n - 1, a, b, c, total + byte_size(built))\n\
             \x20 end\n\
             \x20 def main() do\n\
             \x20   a = :binary.copy(\"x\", 10)\n\
             \x20   IO.inspect(loop({steps}, a, a, a, 0))\n\
             \x20 end\n\
             end\n\
             Main.main()\n"
        );
        binary_allocations(&source, command)
            .values()
            .map(|(allocs, _bytes)| allocs)
            .sum::<u64>()
    };
    (allocs(2000) - allocs(1000)) / 1000
}

/// An interpolated string is one construction of all its pieces, so it
/// places one binary however many holes it has, where a chain of `<>` over
/// its five pieces placed four.
#[test]
fn an_interpolation_places_one_binary() {
    for command in ["run", "interp"] {
        assert_eq!(
            binary_allocations_per_step("\"#{a}-#{b}-#{c}\"", command),
            1,
            "{command}: three holes and two separators are one construction"
        );
        assert_eq!(
            binary_allocations_per_step("a <> \"-\" <> b <> \"-\" <> c", command),
            1,
            "{command}: a chain of `<>` is one construction"
        );
    }
}

const ALLOCS_PROBE: &str = "def main(), do: dbg(System.alloc_stats()[:allocs])\n";

/// Intent: memory counting is off unless asked for, so a memory figure reads
/// `:disabled`; `--count memory` and `--count all` turn it on, and the figure
/// is an integer.
#[test]
fn count_switches_memory_counters_on_for_run_and_interp() {
    let source_path = ScratchPath::new("fz2_count_probe", ".fz");
    write(&source_path, ALLOCS_PROBE).expect("write count probe");

    for command in ["run", "interp"] {
        let off = run_fz2(&[OsStr::new(command), source_path.as_os_str()]);
        assert_successful_stdout(&off, ":disabled\n", &format!("fz2 {command}"));
        for name in ["memory", "all"] {
            let on = run_fz2(&[
                OsStr::new(command),
                OsStr::new("--count"),
                OsStr::new(name),
                source_path.as_os_str(),
            ]);
            assert!(on.status.success(), "{command} --count {name}: {}", output_text(&on));
            let printed = String::from_utf8_lossy(&on.stdout);
            assert!(
                printed.trim().parse::<u64>().is_ok(),
                "{command} --count {name} prints an integer, got {printed:?}"
            );
        }
    }
}

/// Intent: a built binary keeps the counting it was built with.
#[test]
fn a_built_binary_keeps_the_counting_it_was_built_with() {
    let source_path = ScratchPath::new("fz2_count_build_probe", ".fz");
    write(&source_path, ALLOCS_PROBE).expect("write count probe");

    for (flags, counted) in [(&[][..], false), (&["--count", "memory"][..], true)] {
        let binary = ScratchPath::new("fz2_count_build_probe_bin", "");
        let mut args = vec![OsStr::new("build")];
        args.extend(flags.iter().map(OsStr::new));
        args.extend([source_path.as_os_str(), OsStr::new("-o"), binary.as_os_str()]);
        let built = run_fz2(&args);
        assert!(built.status.success(), "build {flags:?}: {}", output_text(&built));
        let ran = Command::new(binary.as_os_str()).output().expect("run built binary");
        let printed = String::from_utf8_lossy(&ran.stdout);
        assert_eq!(
            printed.trim().parse::<u64>().is_ok(),
            counted,
            "built with {flags:?} printed {printed:?}"
        );
    }
}

/// Intent: a counter name nobody defined is refused, naming the ones there are.
#[test]
fn count_refuses_a_counter_that_does_not_exist() {
    let source_path = ScratchPath::new("fz2_count_unknown", ".fz");
    write(&source_path, ALLOCS_PROBE).expect("write count probe");

    let out = run_fz2(&[
        OsStr::new("run"),
        OsStr::new("--count"),
        OsStr::new("everything"),
        source_path.as_os_str(),
    ]);
    assert!(!out.status.success());
    let text = output_text(&out);
    assert!(
        text.contains("no counter named `everything`") && text.contains("memory"),
        "{text}"
    );
}

/// Intent: `fz2 test` runs each test in a child that counts what the parent
/// was told to count.
#[test]
fn test_forwards_count_to_each_test_it_runs() {
    let source_path = ScratchPath::new("fz2_count_test", ".fz");
    write(
        &source_path,
        "test(:allocs_are_counted, do: is_integer(System.alloc_stats()[:allocs]) || raise(\"allocs are not counted\"))\n",
    )
    .expect("write count test");

    for interp in [false, true] {
        let door: &[&str] = if interp { &["test", "--interp"] } else { &["test"] };
        let run = |count: &[&str]| {
            let mut args: Vec<&OsStr> = door.iter().map(OsStr::new).collect();
            args.extend(count.iter().map(OsStr::new));
            args.push(source_path.as_os_str());
            run_fz2(&args)
        };
        assert!(
            !run(&[]).status.success(),
            "interp {interp}: off, the figure is :disabled"
        );
        let counted = run(&["--count", "memory"]);
        assert!(counted.status.success(), "interp {interp}: {}", output_text(&counted));
    }
}

/// Intent: the keys `System.alloc_stats/0` declares are the keys the runtime
/// writes, so the type and the map cannot drift apart. The declared keys are
/// read from the `alloc_stats` type in `lib/system.fz`, the written keys from a
/// run that prints them.
#[test]
fn alloc_stats_declares_exactly_the_keys_the_runtime_writes() {
    let library = include_str!("../lib/system.fz");
    let declared_type = library
        .split("@type alloc_stats() ::")
        .nth(1)
        .and_then(|rest| rest.split("\n        }").next())
        .expect("lib/system.fz declares the alloc_stats type");
    let declared: BTreeSet<String> = declared_type
        .lines()
        .filter_map(|line| line.trim().split_once(": ").map(|(key, _)| key.to_owned()))
        .collect();

    let source_path = ScratchPath::new("fz2_alloc_stats_keys", ".fz");
    write(
        &source_path,
        "def main(), do: dbg(Enum.sort(Map.keys(System.alloc_stats())))\n",
    )
    .expect("write keys probe");
    let out = run_fz2(&[OsStr::new("run"), source_path.as_os_str()]);
    assert!(out.status.success(), "{}", output_text(&out));
    let written: BTreeSet<String> = String::from_utf8_lossy(&out.stdout)
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']')
        .split(", ")
        .map(|key| key.trim_start_matches(':').to_owned())
        .collect();

    assert!(declared.len() > 30, "the type names every key: {declared:?}");
    assert_eq!(declared, written, "declared keys against the keys the runtime writes");
}
