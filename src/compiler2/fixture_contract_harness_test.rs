use super::fixture_facts::{canonical_call_edge_facts, render_canonical_call_edge_snapshot};
use super::pull::{ProductKey, ProductRequestId};
use super::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::compiler2::{Job, JobStartCause};
use crate::telemetry::ConfiguredTelemetry;
use crate::telemetry::handler::{Event, Handler};
use fz_fixture_metadata::{
    EdgeAssertion, FixtureMetadata, MetricAssertion, fixture_frontmatter_prefix_bytes, parse_fixture_metadata,
};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

#[derive(Debug)]
struct ContractFixture {
    path: PathBuf,
    name: String,
    source: String,
    contract: FixtureMetadata,
}

#[derive(Debug)]
struct EvaluatedFixture {
    facts: Vec<super::fixture_facts::CanonicalCallEdgeFact>,
    snapshot: String,
    metrics: BTreeMap<String, u64>,
}

/// Counts the events of one name that reach the telemetry bus.
struct EventCounter {
    name: &'static [&'static str],
    count: Arc<Mutex<u64>>,
}

impl EventCounter {
    fn new(name: &'static [&'static str]) -> Self {
        Self {
            name,
            count: Arc::default(),
        }
    }

    fn handler(&self) -> Box<dyn Handler> {
        let count = Arc::clone(&self.count);
        let name = self.name;
        Box::new(move |event: &Event<'_, '_, '_>| {
            if event.name == name {
                *count.lock().expect("event counter lock") += 1;
            }
        })
    }

    fn get(&self) -> u64 {
        *self.count.lock().expect("event counter lock")
    }
}

const CLASH_FOLDED: &[&str] = &["fz", "compiler2", "type", "clash_folded"];
const JOB: &[&str] = &["fz", "compiler2", "job"];
const PRODUCT_REQUESTED: &[&str] = &["fz", "compiler2", "pull", "product", "requested"];

fn discover_contract_fixtures() -> Vec<ContractFixture> {
    let filter = std::env::var("FIXTURE2_CONTRACT_FILTER").ok();
    let mut pending = vec![PathBuf::from("fixtures2"), PathBuf::from("fixtures")];
    let mut paths = Vec::new();
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir).unwrap_or_else(|e| panic!("read {}: {}", dir.display(), e)) {
            let path = entry.expect("fixtures2 entry").path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|ext| ext == "fz") {
                paths.push(path);
            }
        }
    }
    let mut fixtures = paths
        .into_iter()
        .filter_map(|path| {
            let source = fs::read_to_string(&path).expect("fixture source");
            let contract = parse_fixture_metadata(&source).expect("fixture frontmatter parse")?;
            if !contract.participates_in_compiler_contracts() {
                return None;
            }
            let name = path.file_stem().expect("fixture stem").to_string_lossy().into_owned();
            if filter.as_ref().is_some_and(|filter| !name.contains(filter)) {
                return None;
            }
            Some(ContractFixture {
                path,
                name,
                source,
                contract,
            })
        })
        .collect::<Vec<_>>();
    fixtures.sort_by(|left, right| left.name.cmp(&right.name));
    fixtures
}

fn evaluate_fixture(fixture: &ContractFixture) -> EvaluatedFixture {
    let root = fixture
        .contract
        .compiler
        .root
        .as_ref()
        .unwrap_or_else(|| panic!("fixture {} is missing `root:`", fixture.name));

    let tel = ConfiguredTelemetry::new();
    let clash_folded = EventCounter::new(CLASH_FOLDED);
    tel.attach(clash_folded.name, clash_folded.handler());
    let product_requested = Rc::new(Cell::new(0u64));
    let counted_requests = Rc::clone(&product_requested);
    tel.attach_raw_event2::<ProductKey, ProductRequestId, _>(PRODUCT_REQUESTED, move |_, _, _, _, _| {
        counted_requests.set(counted_requests.get() + 1);
    });

    let jobs_started = Rc::new(Cell::new(0u64));
    let counted_jobs = Rc::clone(&jobs_started);
    tel.attach_raw_span2_0::<Job, JobStartCause, _, _, _>(
        JOB,
        move |_, _, _, _, _| counted_jobs.set(counted_jobs.get() + 1),
        |_, _, _, _| {},
        |_, _, _, _| {},
    );

    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some(fixture.path.display().to_string()),
        text: fixture.source.clone(),
    });
    let root_id = compiler.submit_root(RootSubmission {
        module_name: None,
        name: root.name.clone(),
        arity: root.arity,
        need: ExecutableNeed::Value,
    });
    let executables = compiler.product_executable_inventory(root_id).unwrap_or_else(|error| {
        panic!(
            "fixture {} should compile and settle through the product path: {error}",
            fixture.name
        )
    });
    let world = compiler.world();

    let prefix = fixture_frontmatter_prefix_bytes(&fixture.source)
        .expect("fixture frontmatter prefix")
        .unwrap_or(0);
    let root_code = world.function_definition(world.root_function(root_id)).0.owner;
    let inventory = executables
        .iter()
        .map(|executable| executable.activation.clone())
        .collect::<Vec<_>>();
    let facts = normalize_fact_spans(canonical_call_edge_facts(world, root_id, &inventory), prefix);
    let snapshot = render_canonical_call_edge_snapshot(&facts);
    let local_activations = executables
        .iter()
        .map(|executable| &executable.activation)
        .collect::<crate::fast_hash::HashSet<_>>()
        .into_iter()
        .filter(|activation| world.function_definition(activation.function).0.owner == root_code)
        .count() as u64;
    let local_executables = executables
        .iter()
        .filter(|executable| world.function_definition(executable.activation.function).0.owner == root_code)
        .count() as u64;
    let mut metrics = BTreeMap::new();
    metrics.insert("semantic.activations".to_string(), local_activations);
    metrics.insert("semantic.executables".to_string(), local_executables);
    metrics.insert("semantic.callsites".to_string(), facts.len() as u64);
    metrics.insert("call_edges.count".to_string(), facts.len() as u64);
    metrics.insert("type.clash_folded".to_string(), clash_folded.get());
    metrics.insert("pull.product.requested".to_string(), product_requested.get());
    metrics.insert("compile.jobs".to_string(), jobs_started.get());
    metrics.insert(
        "backend.construction_wrappers".to_string(),
        compiler.retained_backend_program(root_id).construction_wrappers().len() as u64,
    );

    EvaluatedFixture {
        facts,
        snapshot,
        metrics,
    }
}

fn normalize_fact_spans(
    facts: Vec<super::fixture_facts::CanonicalCallEdgeFact>,
    prefix: u32,
) -> Vec<super::fixture_facts::CanonicalCallEdgeFact> {
    facts
        .into_iter()
        .map(|mut fact| {
            fact.caller = normalize_label_spans(&fact.caller, prefix);
            fact.callsite = normalize_label_spans(&fact.callsite, prefix);
            fact.return_ty = normalize_label_spans(&fact.return_ty, prefix);
            for target in &mut fact.targets {
                target.target = normalize_label_spans(&target.target, prefix);
                target.return_ty = normalize_label_spans(&target.return_ty, prefix);
                for input in &mut target.input_types {
                    *input = normalize_label_spans(input, prefix);
                }
            }
            fact
        })
        .collect()
}

fn normalize_label_spans(label: &str, prefix: u32) -> String {
    let mut out = String::with_capacity(label.len());
    let mut index = 0usize;
    while index < label.len() {
        let ch = label[index..].chars().next().expect("char at byte offset");
        if ch != '@' {
            out.push(ch);
            index += ch.len_utf8();
            continue;
        }
        let bytes = label.as_bytes();
        let start_digits = take_digits(bytes, index + 1);
        if start_digits == index + 1 || start_digits >= bytes.len() || bytes[start_digits] != b'-' {
            out.push('@');
            index += 1;
            continue;
        }
        let end_digits = take_digits(bytes, start_digits + 1);
        if end_digits == start_digits + 1 {
            out.push('@');
            index += 1;
            continue;
        }
        let start = label[index + 1..start_digits].parse::<u32>().expect("span start");
        let end = label[start_digits + 1..end_digits].parse::<u32>().expect("span end");
        out.push('@');
        out.push_str(&(start - prefix).to_string());
        out.push('-');
        out.push_str(&(end - prefix).to_string());
        index = end_digits;
    }
    out
}

fn take_digits(bytes: &[u8], mut index: usize) -> usize {
    while index < bytes.len() && bytes[index].is_ascii_digit() {
        index += 1;
    }
    index
}

fn snapshot_sidecar_path(path: &Path, snapshot_name: &str) -> PathBuf {
    sibling_with_suffix(path, snapshot_name)
}

fn actual_artifact_path(path: &Path, artifact: &str) -> PathBuf {
    sibling_with_suffix(path, &format!("actual.{artifact}"))
}

fn sibling_with_suffix(path: &Path, suffix: &str) -> PathBuf {
    let stem = path.file_stem().expect("fixture stem").to_string_lossy();
    path.with_file_name(format!("{stem}.{suffix}"))
}

fn bless_enabled() -> bool {
    std::env::var_os("BLESS").is_some()
}

fn check_fixture_metrics(fixture: &ContractFixture, evaluated: &EvaluatedFixture) -> Option<String> {
    let metrics = &fixture.contract.compiler.metric_assertions;
    if metrics.is_empty() {
        return None;
    }
    let mut failures = Vec::new();
    for MetricAssertion { name, expected } in metrics {
        let actual = evaluated
            .metrics
            .get(name)
            .copied()
            .unwrap_or_else(|| panic!("fixture {} requested unknown metric `{name}`", fixture.name));
        if actual != *expected {
            failures.push(format!("{name}: expected {expected}, actual {actual}"));
        }
    }
    if failures.is_empty() {
        let _ = fs::remove_file(actual_artifact_path(&fixture.path, "contract_metrics"));
        return None;
    }
    let actual = evaluated
        .metrics
        .iter()
        .map(|(name, value)| format!("{name}: {value}"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(
        actual_artifact_path(&fixture.path, "contract_metrics"),
        format!("{actual}\n"),
    )
    .expect("write actual contract metrics");
    Some(format!(
        "fixture {} metric assertion failure(s):\n{}",
        fixture.name,
        failures.join("\n")
    ))
}

fn check_fixture_edges(fixture: &ContractFixture, evaluated: &EvaluatedFixture) -> Option<String> {
    let edges = &fixture.contract.compiler.edge_assertions;
    if edges.is_empty() {
        return None;
    }
    let mut failures = Vec::new();
    for EdgeAssertion {
        caller,
        callsite,
        dispatch,
        target,
    } in edges
    {
        let matched = evaluated.facts.iter().any(|fact| {
            fact.caller == *caller
                && fact.callsite == *callsite
                && fact.dispatch == *dispatch
                && fact.targets.iter().any(|candidate| candidate.target == *target)
        });
        if !matched {
            failures.push(format!("{caller} | {callsite} | {dispatch} | {target}"));
        }
    }
    if failures.is_empty() {
        let _ = fs::remove_file(actual_artifact_path(&fixture.path, "contract_edges"));
        return None;
    }
    fs::write(
        actual_artifact_path(&fixture.path, "contract_edges"),
        &evaluated.snapshot,
    )
    .expect("write actual contract edges");
    Some(format!(
        "fixture {} edge assertion failure(s):\n{}\nactual canonical snapshot:\n{}",
        fixture.name,
        failures.join("\n"),
        evaluated.snapshot
    ))
}

fn check_fixture_snapshot(fixture: &ContractFixture, evaluated: &EvaluatedFixture) -> Option<String> {
    let snapshot_name = fixture.contract.compiler.call_edge_snapshot.as_deref()?;
    let snapshot_path = snapshot_sidecar_path(&fixture.path, snapshot_name);
    if bless_enabled() {
        fs::write(&snapshot_path, &evaluated.snapshot).expect("bless canonical snapshot");
        let _ = fs::remove_file(actual_artifact_path(&fixture.path, "call_edges"));
        return None;
    }
    let expected = fs::read_to_string(&snapshot_path).unwrap_or_else(|_| {
        panic!(
            "fixture {} is missing snapshot {}",
            fixture.name,
            snapshot_path.display()
        )
    });
    if expected == evaluated.snapshot {
        let _ = fs::remove_file(actual_artifact_path(&fixture.path, "call_edges"));
        return None;
    }
    fs::write(actual_artifact_path(&fixture.path, "call_edges"), &evaluated.snapshot)
        .expect("write actual canonical snapshot");
    Some(format!(
        "fixture {} snapshot mismatch ({}).\nexpected:\n{}\nactual:\n{}",
        fixture.name,
        snapshot_path.display(),
        expected,
        evaluated.snapshot
    ))
}

fn require_fixtures(fixtures: &[ContractFixture]) {
    assert!(
        !fixtures.is_empty(),
        "no fixtures2 compiler contracts selected; \
         set FIXTURE2_CONTRACT_FILTER only when you intend to narrow the run"
    );
}

#[test]
fn compiler2_contracts() {
    let fixtures = discover_contract_fixtures();
    require_fixtures(&fixtures);
    let mut failures = Vec::new();
    for fixture in &fixtures {
        let evaluated = evaluate_fixture(fixture);
        failures.extend(check_fixture_metrics(fixture, &evaluated));
        failures.extend(check_fixture_edges(fixture, &evaluated));
        failures.extend(check_fixture_snapshot(fixture, &evaluated));
    }
    assert!(
        failures.is_empty(),
        "compiler2 contract failure(s):\n\n{}",
        failures.join("\n\n")
    );
}
