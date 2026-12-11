use std::cell::Cell;
use std::env::temp_dir;
use std::fs::{read_to_string, remove_file};
use std::io::Write;
use std::process::id as process_id;
use std::rc::Rc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use crate::telemetry::capture::vec_writer;
use crate::telemetry::event::{Measurements, Metadata};
use crate::telemetry::handler::{Event, EventKind};
use crate::telemetry::{ConfiguredTelemetry, Telemetry as _, TelemetryExt as _};

use super::*;

fn make_event<'ev, 'meas, 'meta>(
    name: &'ev [&'static str],
    kind: EventKind,
    m: &'ev Measurements<'meas>,
    md: &'ev Metadata<'meta>,
) -> Event<'ev, 'meas, 'meta> {
    Event {
        name,
        kind,
        measurements: m,
        metadata: md,
        span_id: 0,
        parent_span_id: 0,
    }
}

fn capture_jsonl(ev: &Event<'_, '_, '_>) -> String {
    let (buf, w) = vec_writer();
    let backend = JsonlBackend::new_writer(w);
    backend.handle(ev);
    backend.flush();
    String::from_utf8(buf.borrow().clone()).unwrap()
}

struct CountingWriter {
    writes: Rc<Cell<usize>>,
    flushes: Rc<Cell<usize>>,
}

struct PartialThenErrorWriter {
    bytes: Rc<RefCell<Vec<u8>>>,
    calls: Rc<Cell<usize>>,
}

impl Write for PartialThenErrorWriter {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let call = self.calls.get();
        self.calls.set(call + 1);
        if call == 0 {
            let written = bytes.len() / 2;
            self.bytes.borrow_mut().extend_from_slice(&bytes[..written]);
            Ok(written)
        } else if call == 1 {
            Err(std::io::Error::other("injected write failure"))
        } else {
            self.bytes.borrow_mut().extend_from_slice(bytes);
            Ok(bytes.len())
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl Write for CountingWriter {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.writes.set(self.writes.get() + 1);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.flushes.set(self.flushes.get() + 1);
        Ok(())
    }
}

#[test]
fn jsonl_batches_writes_and_flushes_at_the_owner_boundary() {
    let writes = Rc::new(Cell::new(0));
    let flushes = Rc::new(Cell::new(0));
    let backend = JsonlBackend::new_public_writer(CountingWriter {
        writes: writes.clone(),
        flushes: flushes.clone(),
    });
    let measurements = Measurements::new();
    let metadata = Metadata::new();
    let event = make_event(&["fz", "lexer", "pass"], EventKind::Event, &measurements, &metadata);
    backend.handle(&event);
    backend.handle(&event);
    assert_eq!(writes.get(), 0);
    assert_eq!(flushes.get(), 0);
    backend.flush();
    assert_eq!(writes.get(), 1);
    assert_eq!(flushes.get(), 1);
}

#[test]
fn default_jsonl_backend_retains_internal_compiler_events() {
    let (buf, writer) = vec_writer();
    let backend = JsonlBackend::new_writer(writer);
    let measurements = Measurements::new();
    let metadata = Metadata::new();
    for name in [
        &["fz", "compiler2", "work_graph", "applied"][..],
        &["fz", "compiler2", "drive", "timed_out"][..],
    ] {
        backend.handle(&make_event(name, EventKind::Event, &measurements, &metadata));
    }
    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    assert!(output.contains("\"work_graph\",\"applied\""));
    assert!(output.contains("\"drive\",\"timed_out\""));
}

#[test]
fn compiler_drive_and_job_spans_render_raw_authorities() {
    let telemetry = ConfiguredTelemetry::new();
    let (buf, writer) = vec_writer();
    JsonlBackend::new_writer(writer).install(&telemetry);
    let mut compiler = crate::compiler2::Compiler2::new(telemetry);
    compiler.submit_code(crate::compiler2::CodeSubmission {
        name: Some("raw_span.fz".to_string()),
        text: "def main(), do: 0\n".to_string(),
    });

    let outcome = compiler.drive();

    assert!(matches!(outcome, fz_engine::DriveOutcome::Resolved));
    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    let drive = output
        .lines()
        .filter(|line| line.contains("\"name\":[\"fz\",\"compiler2\",\"drive\"]"))
        .collect::<Vec<_>>();
    let jobs = output
        .lines()
        .filter(|line| line.contains("\"name\":[\"fz\",\"compiler2\",\"job\"]"))
        .collect::<Vec<_>>();
    assert_eq!(drive.len(), 2);
    assert!(drive[0].contains("\"kind\":\"span_start\""));
    assert!(drive[1].contains("\"kind\":\"span_stop\""));
    assert!(drive[1].contains("\"outcome\":{\"opaque_type\":"));
    assert!(drive[1].contains("\"status\":\"resolved\""));
    assert!(!drive[1].contains("jobs_ran"));
    assert_eq!(jobs.len(), 2);
    assert!(jobs[0].contains("\"kind\":\"span_start\""));
    assert!(jobs[0].contains("\"job\":{\"opaque_type\":"));
    assert!(jobs[0].contains("\"cause\":{\"opaque_type\":"));
    assert!(jobs[0].contains("\"reason\":\""));
    assert!(jobs[1].contains("\"kind\":\"span_stop\""));
    assert!(!jobs[1].contains("\"world\":"));
    assert!(!jobs[1].contains("\"completion\":"));
    assert_ne!(jobs[0].split("\"parent_span_id\":").nth(1), Some("0"));
}

#[test]
fn jsonl_retries_only_the_unsent_suffix_after_a_partial_write_error() {
    let bytes = Rc::new(RefCell::new(Vec::new()));
    let calls = Rc::new(Cell::new(0));
    let backend = JsonlBackend::new_public_writer(PartialThenErrorWriter {
        bytes: bytes.clone(),
        calls,
    });
    let measurements = Measurements::new();
    let metadata = Metadata::new();
    let event = make_event(&["fz", "lexer", "pass"], EventKind::Event, &measurements, &metadata);
    backend.handle(&event);
    backend.flush();
    let prefix = bytes.borrow().len();
    assert!(prefix > 0);
    backend.flush();
    let output = String::from_utf8(bytes.borrow().clone()).unwrap();
    assert_eq!(output.lines().count(), 1, "retry must not duplicate the sent prefix");
}

#[test]
fn event_line_is_valid_json_object() {
    let (m, md) = (Measurements::new(), Metadata::new());
    let ev = make_event(&["fz", "test", "ping"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    // Must end with newline
    assert!(line.ends_with('\n'), "missing trailing newline");
    let trimmed = line.trim_end();
    // Must start with { and end with }
    assert!(trimmed.starts_with('{'));
    assert!(trimmed.ends_with('}'));
    // Must contain the name array
    assert!(trimmed.contains("\"fz\""));
    assert!(trimmed.contains("\"test\""));
    assert!(trimmed.contains("\"ping\""));
    assert!(trimmed.contains("\"kind\":\"event\""));
}

#[test]
fn measurements_and_metadata_serialised() {
    let m = crate::measurements! { count: 7usize };
    let md = crate::metadata! { label: "hello" };
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    assert!(line.contains("\"count\":7"), "count not found: {}", line);
    assert!(line.contains("\"label\":\"hello\""), "label not found: {}", line);
}

#[test]
fn span_stop_has_elapsed_ns() {
    let (m, md) = (crate::measurements! { elapsed_ns: 9999u64 }, Metadata::new());
    let ev = Event {
        name: &["fz", "span"],
        kind: EventKind::SpanStop,
        measurements: &m,
        metadata: &md,
        span_id: 1,
        parent_span_id: 0,
    };
    let line = capture_jsonl(&ev);
    assert!(line.contains("\"elapsed_ns\":9999"), "elapsed: {}", line);
}

#[test]
fn numeric_values_correct() {
    let (m, md) = (crate::measurements! { a: -5i64, b: 0u64, c: 2.5f64 }, Metadata::new());
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    assert!(line.contains("\"a\":-5"), "{}", line);
    assert!(line.contains("\"b\":0"), "{}", line);
    assert!(line.contains("\"c\":2.5"), "{}", line);
}

#[test]
fn bytes_value_renders_as_length_tag() {
    let (m, md) = (Measurements::new(), crate::metadata! { blob: vec![1u8, 2, 3] });
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    assert!(line.contains("\"blob\":\"<3 bytes>\""), "{}", line);
}

#[test]
fn string_sequence_renders_as_json_array() {
    let (m, md) = (
        Measurements::new(),
        crate::metadata! { call_edges: vec!["Direct".to_string(), "Cont".to_string()] },
    );
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    assert!(line.contains("\"call_edges\":[\"Direct\",\"Cont\"]"), "{}", line);
}

#[test]
fn opaque_values_render_as_type() {
    let payload = 99usize;
    let m = Measurements::new();
    let md = crate::metadata! {
        keep: "yes",
        payload: crate::telemetry::opaque(&payload),
    };
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    assert!(line.contains("\"keep\":\"yes\""), "{}", line);
    assert!(line.contains("\"payload\":{\"opaque_type\":\"usize\"}"), "{}", line);
}

#[test]
fn string_escaping_handles_special_chars() {
    let (m, md) = (Measurements::new(), crate::metadata! { msg: "hello\nworld\t\"end\"" });
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    assert!(line.contains("\\n"), "newline not escaped: {}", line);
    assert!(line.contains("\\t"), "tab not escaped: {}", line);
    assert!(line.contains("\\\""), "quote not escaped: {}", line);
}

#[test]
fn time_ns_is_present_and_numeric() {
    let (m, md) = (Measurements::new(), Metadata::new());
    let ev = make_event(&["fz", "test", "ping"], EventKind::Event, &m, &md);
    let line = capture_jsonl(&ev);
    // Extract the time_ns value — must exist and parse as a u64.
    let after = line.split("\"time_ns\":").nth(1).expect("time_ns missing");
    let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
    assert!(!digits.is_empty(), "time_ns has no digits: {}", line);
    digits.parse::<u64>().expect("time_ns is not a valid u64");
}

#[test]
fn time_ns_increases_across_events() {
    let (buf, w) = vec_writer();
    let backend = JsonlBackend::new_writer_with_clock(w, Clock::ticking());
    let (m, md) = (Measurements::new(), Metadata::new());
    let ev = make_event(&["x"], EventKind::Event, &m, &md);
    backend.handle(&ev);
    backend.handle(&ev);
    backend.flush();
    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    let times: Vec<u64> = output
        .lines()
        .map(|l| {
            let after = l.split("\"time_ns\":").nth(1).unwrap();
            after
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse::<u64>()
                .unwrap()
        })
        .collect();
    assert_eq!(times.len(), 2);
    assert_eq!(times, vec![1, 2], "each line is stamped with the clock's next reading");
}

#[test]
fn through_configured_telemetry_roundtrips() {
    let (buf, w) = vec_writer();
    let tel = ConfiguredTelemetry::new();
    JsonlBackend::new_writer(w).install(&tel);

    tel.dispatch(
        &["fz", "lexer", "pass"],
        &crate::measurements! { token_count: 42usize },
        &Metadata::new(),
    );

    drop(tel);

    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    assert!(output.contains("\"fz\""), "{}", output);
    assert!(output.contains("\"lexer\""), "{}", output);
    assert!(output.contains("\"pass\""), "{}", output);
    assert!(output.contains("\"token_count\":42"), "{}", output);
    // Exactly one line (newline-terminated)
    assert_eq!(output.lines().count(), 1);
}

#[test]
fn callable_owner_settlement_renders_its_existing_obligations() {
    use crate::compiler2::pull::{ProductValue, TransportCarrier, TransportLayout};
    use crate::compiler2::transport::{CallableConstructionOwner, ShapeId};
    let value = ProductValue::CallableConstruction(Rc::new(CallableConstructionOwner {
        layout: TransportLayout {
            structural: ShapeId::for_test(17),
            carrier: TransportCarrier::Absent,
        },
        construction: None,
        callable_facts: Default::default(),
        boundary_facts: Default::default(),
    }));
    let measurements = Measurements::new();
    let metadata = crate::metadata! { value: crate::telemetry::opaque(&value) };
    let event = make_event(&["test"], EventKind::Event, &measurements, &metadata);
    let json: serde_json::Value = serde_json::from_str(&capture_jsonl(&event)).unwrap();
    let answer = &json["metadata"]["value"];
    assert_eq!(answer["structural_shape_id"], 17);
    assert_eq!(answer["carrier"], "absent");
    assert_eq!(answer["construction"], false);
    assert_eq!(answer["callable_facts"], 0);
    assert_eq!(answer["boundary_facts"], 0);
}

#[test]
fn pull_product_settled_renders_the_value_authority() {
    let (buf, writer) = vec_writer();
    let telemetry = ConfiguredTelemetry::new();
    JsonlBackend::new_writer(writer).install(&telemetry);
    let product = crate::compiler2::pull::ProductKey::RootBackendProduct(crate::compiler2::RootId::for_test(9));
    let value = crate::compiler2::pull::ProductValue::Unit;
    let settlement = crate::compiler2::pull::ProductSettlement {
        generation: 1,
        changed: true,
        group: None,
    };
    telemetry.raw_event3(
        &["fz", "compiler2", "pull", "product", "settled"],
        &product,
        &value,
        &settlement,
    );
    drop(telemetry);

    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    assert_eq!(output.lines().count(), 1);
    assert!(output.contains("\"value\""), "{output}");
    assert!(output.contains("\"settlement\""), "{output}");
    assert!(output.contains("\"generation\":1"), "{output}");
    assert!(output.contains("\"changed\":true"), "{output}");
    assert!(output.contains("\"group\":null"), "{output}");
    assert!(!output.contains("\"product\",\"produced\""), "{output}");
    assert!(!output.contains("\"product\",\"waited\""), "{output}");
}

#[test]
fn product_validation_work_survives_the_public_trace_boundary() {
    let (buf, writer) = vec_writer();
    let telemetry = ConfiguredTelemetry::new();
    JsonlBackend::new_public_writer(writer).install(&telemetry);
    let product = crate::compiler2::pull::ProductKey::RootBackendProduct(crate::compiler2::RootId::for_test(9));
    let work = crate::compiler2::pull::ProductValidation {
        vertex_visits: 8,
        edge_scans: 16,
        witness_visits: 0,
        witness_updates: 7,
        cursor_rewinds: 3,
        mutation_admissions: 5,
        mutation_pops: 4,
        mutation_edges: 2,
        reparent_candidates: 6,
        reparent_proof_nodes: 9,
        ordering_comparisons: 0,
    };
    telemetry.raw_event2(&["fz", "compiler2", "pull", "product", "validation"], &product, &work);
    drop(telemetry);
    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    assert_eq!(output.lines().count(), 1);
    let event: serde_json::Value = serde_json::from_str(&output).unwrap();
    let measured = &event["metadata"]["work"];
    assert_eq!(measured["vertex_visits"], 8);
    assert_eq!(measured["edge_scans"], 16);
    assert_eq!(measured["witness_updates"], 7);
    assert_eq!(measured["cursor_rewinds"], 3);
    assert_eq!(measured["mutation_admissions"], 5);
    assert_eq!(measured["mutation_pops"], 4);
    assert_eq!(measured["mutation_edges"], 2);
    assert_eq!(measured["reparent_candidates"], 6);
    assert_eq!(measured["reparent_proof_nodes"], 9);
    assert_eq!(measured["ordering_comparisons"], 0);
}

#[test]
fn drive_spend_survives_the_public_trace_boundary() {
    let (buf, writer) = vec_writer();
    let telemetry = ConfiguredTelemetry::new();
    JsonlBackend::new_public_writer(writer).install(&telemetry);
    let product = crate::compiler2::pull::ProductKey::RootBackendProduct(crate::compiler2::RootId::for_test(9));
    let report = crate::compiler2::pull::ProductDriveReport {
        requests: 49_760,
        budget: 50_000,
        answers: fz_types::HandleAnswerTally {
            lane: fz_types::AnswerCounts {
                asks: 400_000,
                repeats: 398_894,
                live: 1_106,
            },
            clash_fold: fz_types::AnswerCounts {
                asks: 4_874,
                repeats: 4_026,
                live: 848,
            },
            self_key: fz_types::AnswerCounts {
                asks: 12_000,
                repeats: 11_000,
                live: 1_000,
            },
        },
    };
    telemetry.raw_event2(&["fz", "compiler2", "pull", "drive", "finished"], &product, &report);
    drop(telemetry);
    let output = String::from_utf8(buf.borrow().clone()).unwrap();
    assert_eq!(output.lines().count(), 1);
    let event: serde_json::Value = serde_json::from_str(&output).unwrap();
    assert_eq!(event["metadata"]["requests"], 49_760);
    assert_eq!(event["metadata"]["budget"], 50_000);
    assert_eq!(event["metadata"]["lane_asks"], 400_000);
    assert_eq!(event["metadata"]["lane_repeats"], 398_894);
    assert_eq!(event["metadata"]["lane_live"], 1_106);
    assert_eq!(event["metadata"]["clash_fold_asks"], 4_874);
    assert_eq!(event["metadata"]["clash_fold_repeats"], 4_026);
    assert_eq!(event["metadata"]["clash_fold_live"], 848);
    assert_eq!(event["metadata"]["self_key_asks"], 12_000);
    assert_eq!(event["metadata"]["self_key_repeats"], 11_000);
    assert_eq!(event["metadata"]["self_key_live"], 1_000);
    assert_eq!(event["metadata"]["product"]["kind"], "root_backend_product");
}

#[test]
fn opposite_mint_histories_render_byte_identical_multi_element_owner_batches() {
    use crate::compiler2::DependencyKey;
    use crate::compiler2::{ActivationKey, FactKey, FunctionId, RootId};
    use fz_engine::SemanticOrd as _;
    use fz_engine::{FactChange, FactMovement, FactState, FactUse};

    fn canonicalize_arrows(
        value: &serde_json::Value,
        arrows: &crate::fast_hash::HashMap<u64, &'static str>,
        field: Option<&str>,
    ) -> serde_json::Value {
        match (field, value) {
            (Some("arrow"), serde_json::Value::Number(id)) => serde_json::Value::String(
                arrows
                    .get(&id.as_u64().expect("arrow id is an integer"))
                    .expect("test dictionary covers every activation arrow")
                    .to_string(),
            ),
            (_, serde_json::Value::Object(fields)) => serde_json::Value::Object(
                fields
                    .iter()
                    .map(|(name, value)| (name.clone(), canonicalize_arrows(value, arrows, Some(name))))
                    .collect(),
            ),
            (_, serde_json::Value::Array(values)) => serde_json::Value::Array(
                values
                    .iter()
                    .map(|value| canonicalize_arrows(value, arrows, None))
                    .collect(),
            ),
            _ => value.clone(),
        }
    }

    let render = |non_empty_first: bool| {
        let mut types = crate::compiler2::Types::new();
        let int = types.int();
        let root = RootId::for_test(71);
        let function = FunctionId::from_coordinate(710);
        let (list, non_empty) = if non_empty_first {
            let non_empty = types.non_empty_list(int);
            let non_empty = ActivationKey::from_inputs(root, function, &[non_empty], &mut types);
            let list = types.list(int);
            let list = ActivationKey::from_inputs(root, function, &[list], &mut types);
            (list, non_empty)
        } else {
            let list = types.list(int);
            let list = ActivationKey::from_inputs(root, function, &[list], &mut types);
            let non_empty = types.non_empty_list(int);
            let non_empty = ActivationKey::from_inputs(root, function, &[non_empty], &mut types);
            (list, non_empty)
        };
        let raw_order = list.arrow < non_empty.arrow;
        let keys = if non_empty_first {
            vec![
                FactKey::ReturnType(non_empty.clone()),
                FactKey::ReturnType(list.clone()),
            ]
        } else {
            vec![
                FactKey::ReturnType(list.clone()),
                FactKey::ReturnType(non_empty.clone()),
            ]
        };
        let mut keys = keys.into_iter().map(DependencyKey::Fact).collect::<Vec<_>>();
        keys.sort_by(|left, right| left.semantic_cmp(right, &types));
        let step = fz_engine::AppliedStep {
            changed: keys
                .iter()
                .cloned()
                .map(|key| FactChange::replacing(key, None, Some(1), false, true))
                .collect(),
            movements: keys
                .iter()
                .cloned()
                .map(|key| FactMovement {
                    key,
                    state: FactState {
                        revision: Some(1),
                        settled: true,
                    },
                })
                .collect(),
            wakes: Vec::<fz_engine::Wake<crate::compiler2::Job, DependencyKey>>::new(),
            blocked: keys.into_iter().map(FactUse::settled).collect(),
            publishers_checked: 0,
        };
        let mut body = String::new();
        write_applied_step_body(&mut body, &step);
        let json = format!(
            "{{{}}}",
            body.strip_prefix(',').expect("applied body starts with a field")
        );
        let raw: serde_json::Value = serde_json::from_str(&json).expect("applied step JSON");
        let arrows = crate::fast_hash::HashMap::from_iter([
            (list.arrow.as_u32() as u64, "list-activation"),
            (non_empty.arrow.as_u32() as u64, "non-empty-list-activation"),
        ]);
        (
            raw_order,
            serde_json::to_vec(&canonicalize_arrows(&raw, &arrows, None)).expect("canonical batch JSON"),
        )
    };

    let list_first = render(false);
    let non_empty_first = render(true);
    assert_ne!(
        list_first.0, non_empty_first.0,
        "fixture must deterministically reverse raw arrow ids"
    );
    assert_eq!(
        list_first.1, non_empty_first.1,
        "renderer must preserve the typed owner sequence across opposite mint and insertion histories"
    );
}

#[test]
fn fact_dependency_steps_preserve_the_existing_causal_json_shape() {
    use crate::compiler2::DependencyKey;
    use crate::compiler2::{FactKey, Job, RootId};
    use fz_engine::{Admission, AppliedStep, FactChange, FactMovement, FactState, FactUse, Wake};

    let root = RootId::for_test(7);
    let key = DependencyKey::Fact(FactKey::RootEntry(root));
    let step = AppliedStep {
        changed: vec![FactChange::replacing(key.clone(), None, Some(1), false, true)],
        wakes: vec![Wake {
            cause: FactUse::settled(key.clone()),
            job: Job::SeedRoot(root),
            admission: Admission::Started,
            shift: true,
        }],
        movements: vec![FactMovement {
            key: key.clone(),
            state: FactState {
                revision: Some(1),
                settled: true,
            },
        }],
        blocked: vec![FactUse::settled(key)],
        publishers_checked: 0,
    };
    let mut body = String::new();
    write_applied_step_body(&mut body, &step);
    assert_eq!(
        body,
        concat!(
            ",\"changed\":[{\"kind\":\"RootEntry\",\"root_id\":7,\"old_revision\":null,\"new_revision\":1,\"old_settled\":false,\"new_settled\":true}]",
            ",\"wakes\":[{\"cause\":{\"use\":\"settled\",\"kind\":\"RootEntry\",\"root_id\":7},\"job\":{\"kind\":\"SeedRoot\",\"root_id\":7},\"admission\":\"started\",\"shift\":true}]",
            ",\"movements\":[{\"kind\":\"RootEntry\",\"root_id\":7,\"revision\":1,\"settled\":true}]",
            ",\"blocked\":[{\"kind\":\"RootEntry\",\"root_id\":7}]",
        )
    );
}

#[test]
fn product_dependency_reads_identify_both_the_owner_and_the_product() {
    use crate::compiler2::{DependencyKey, ProductAddress};
    use crate::compiler2::{ProductKey, RootId};
    use fz_engine::FactUse;

    for owner in [7, 8] {
        let dependency = FactUse::settled(DependencyKey::Product(ProductAddress::of(
            ProductKey::RootBackendProduct(RootId::for_test(9)),
            RootId::for_test(owner),
        )));
        let mut body = String::new();
        write_dependency_use_identity(&mut body, &dependency);
        assert_eq!(
            body,
            format!(
                "{{\"use\":\"settled\",\"kind\":\"Product\",\"root_id\":{owner},\"product\":{{\"kind\":\"root_backend_product\",\"root_id\":9}}}}"
            )
        );
    }
}

#[test]
fn incoming_slot_facts_identify_the_exact_root_executable_and_input() {
    use crate::compiler2::incoming_inputs::InputSlot;
    use crate::compiler2::{
        ActivationKey, DependencyKey, ExecutableKey, ExecutableNeed, FactKey, FunctionId, RootId, Types,
    };
    use fz_engine::FactUse;

    let mut types = Types::new();
    let int = types.int();
    let mut identities = crate::fast_hash::HashSet::default();
    for root in [7, 8] {
        for index in [0, 1] {
            let activation = ActivationKey::from_inputs(
                RootId::for_test(root),
                FunctionId::from_coordinate(9),
                &[int, int],
                &mut types,
            );
            let arrow = activation.arrow.as_u32();
            let slot = InputSlot {
                executable: ExecutableKey {
                    activation,
                    need: ExecutableNeed::Value,
                },
                semantic_index: index,
            };
            let dependency = FactUse::settled(DependencyKey::Fact(FactKey::IncomingInputSlot(slot)));
            let mut body = String::new();
            write_dependency_use_identity(&mut body, &dependency);
            let identity: serde_json::Value = serde_json::from_str(&body).expect("typed slot dependency JSON");
            assert_eq!(
                identity,
                serde_json::json!({
                    "use": "settled", "kind": "IncomingInputSlot", "root_id": root,
                    "function_id": 9, "arrow": arrow, "need": "value", "semantic_index": index,
                })
            );
            assert!(
                identities.insert(body),
                "different root/input slots must not collapse in causal replay"
            );
        }
    }
}

#[test]
fn product_movements_are_public_causal_events() {
    use crate::compiler2::{DependencyKey, ProductAddress};
    use crate::compiler2::{Job, ProductKey, RootId};
    use fz_engine::{AppliedStep, FactMovement, FactState};

    let telemetry = ConfiguredTelemetry::new();
    let (buf, writer) = vec_writer();
    JsonlBackend::new_public_writer(writer).install(&telemetry);
    let step = AppliedStep::<Job, DependencyKey> {
        changed: vec![],
        wakes: vec![],
        blocked: vec![],
        movements: vec![FactMovement {
            key: DependencyKey::Product(ProductAddress::of(
                ProductKey::RootBackendProduct(RootId::for_test(7)),
                RootId::for_test(7),
            )),
            state: FactState {
                revision: Some(3),
                settled: true,
            },
        }],
        publishers_checked: 0,
    };
    telemetry.raw_event1(&["fz", "compiler2", "work_graph", "dependencies_moved"], &step);
    drop(telemetry);
    let log = String::from_utf8(buf.borrow().clone()).unwrap();
    let events = log
        .lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(events.len(), 1, "each product movement has one causal record");
    assert_eq!(
        events[0]["metadata"]["step"]["movements"][0]["product"]["kind"],
        "root_backend_product"
    );
    assert_eq!(events[0]["metadata"]["step"]["movements"][0]["revision"], 3);
}

#[test]
fn failed_product_requests_report_the_dependency_that_failed() {
    use crate::compiler2::{DependencyKey, Job, ProductAddress, ProductKey, RootId};
    use fz_engine::DriveOutcome;

    let outcome = DriveOutcome::<Job, DependencyKey>::DependencyFailed {
        dependency: DependencyKey::Product(ProductAddress::of(
            ProductKey::NativeProgram(RootId::for_test(7)),
            RootId::for_test(7),
        )),
    };
    let measurements = Measurements::new();
    let metadata = crate::metadata! { outcome: crate::telemetry::opaque(&outcome) };
    let event = make_event(
        &["fz", "compiler2", "drive"],
        EventKind::SpanStop,
        &measurements,
        &metadata,
    );
    let rendered: serde_json::Value = serde_json::from_str(&capture_jsonl(&event)).unwrap();
    let outcome = &rendered["metadata"]["outcome"];
    assert_eq!(outcome["status"], "dependency_failed");
    assert_eq!(outcome["dependency"]["root_id"], 7);
    assert_eq!(outcome["dependency"]["product"]["kind"], "native_program");
    assert!(outcome.get("job_kind").is_none());
}

#[test]
fn file_backend_flushes_when_telemetry_owner_drops() {
    let path = temp_dir().join(format!(
        "fz_jsonl_flush_{}_{}.jsonl",
        process_id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock before unix epoch")
            .as_nanos()
    ));
    let tel = ConfiguredTelemetry::new();
    JsonlBackend::new_file(&path).expect("open jsonl").install(&tel);

    tel.event_lazy(&["fz", "diag", "error"], || crate::metadata! { code: "spec/violation" });

    drop(tel);

    let output = read_to_string(&path).expect("read live jsonl");
    let _ = remove_file(&path);
    assert!(output.contains("\"name\":[\"fz\",\"diag\",\"error\"]"), "{output}");
    assert!(output.contains("\"code\":\"spec/violation\""), "{output}");
}

/// fz-kdt.69.2: the unresolved edge renders as itself. A reached callsite that
/// names no target is a published VALUE, so the stream must show it — before,
/// the fact simply was not there and the projection wrote nothing at all.
#[test]
fn an_unresolved_callsite_edge_renders_as_itself() {
    use crate::compiler2::{CallSiteResolution, CallSiteSummary, CallTargetSummary, SelectedCallee, World};

    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = world.submit_root(None, "main".to_string(), 0, crate::compiler2::ExecutableNeed::Value);
    let caller = world.root_function(root);
    let activation = crate::compiler2::ActivationKey::from_inputs(root, caller, &[], world.types_mut());
    let unresolved = crate::compiler2::CallSiteKey {
        activation: activation.clone(),
        callsite: crate::compiler2::CallSiteId::from_u32(0),
    };
    let resolved = crate::compiler2::CallSiteKey {
        activation,
        callsite: crate::compiler2::CallSiteId::from_u32(1),
    };
    world.define_callsite_summary(unresolved.clone(), CallSiteResolution::Unresolved);
    world.define_callsite_summary(
        resolved.clone(),
        CallSiteResolution::Resolved(CallSiteSummary {
            last_resort: None,
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::ProviderBoundary(caller),
                surface_inputs: Vec::new(),
                activation: None,
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty: None,
            }],
            return_ty: None,
        }),
    );

    let mut out = String::new();
    write_callsite_resolution(
        &mut out,
        &world,
        world.callsite_resolution(&unresolved).expect("a reached callsite"),
    );
    assert_eq!(out, "{\"unresolved\":true}");

    let mut out = String::new();
    write_callsite_resolution(
        &mut out,
        &world,
        world.callsite_resolution(&resolved).expect("a resolved callsite"),
    );
    assert!(
        out.starts_with("{\"return\":null,\"targets\":[{\"callee\":"),
        "a resolved edge keeps the shape it always had: {out}"
    );
}

/// A recursive return whose value grows each round: `build/1` returns
/// `:start` or a tuple wrapping its own next return, so the fixpoint climbs
/// the ladder one round at a time until the clash fold ends it.
const ASCENDING_RETURN_SOURCE: &str =
    "def build(0), do: :start\ndef build(n), do: {n, build(n - 1)}\ndef main(), do: build(3)\n";

/// Names every function the trace canonicalized, so an assertion can talk
/// about `build/1` rather than about whatever id it drew this run.
fn canon_function_names(trace: &crate::telemetry::public_trace::PublicTrace) -> crate::fast_hash::HashMap<u64, String> {
    trace
        .events_named(&["fz", "compiler2", "canon", "function"])
        .into_iter()
        .map(|event| {
            (
                event.metadata["function_id"].as_u64().expect("a canon function id"),
                event.metadata["canon"]
                    .as_str()
                    .expect("a canon function name")
                    .to_string(),
            )
        })
        .collect()
}

/// The return ascent is the compiler's central cost signal: every round of the
/// semantic fixpoint that moves an activation's return type is one
/// `return_type.defined`. A profile that cannot see it can measure that a
/// compile was slow but not that its returns kept moving, so it belongs in the
/// public stream with the activation it is about and the evidence it
/// installed.
#[test]
fn jsonl_emits_return_type_revisions() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(ASCENDING_RETURN_SOURCE);
    let names = canon_function_names(&trace);

    let defined = trace.events_named(&["fz", "compiler2", "return_type", "defined"]);
    let build_ascents = defined
        .iter()
        .filter(|event| {
            let activation = &event.metadata["activation"];
            names
                .get(&activation["function_id"].as_u64().expect("an activation function id"))
                .is_some_and(|name| name == "build/1")
        })
        .map(|event| {
            let activation = &event.metadata["activation"];
            assert!(
                activation["root_id"].is_u64() && activation["arrow"].is_u64(),
                "a revision names the whole activation, not just its function: {activation}"
            );
            assert!(
                event.semantic["return"].is_string(),
                "a revision carries the evidence it installed: {}",
                event.semantic
            );
            event.semantic["ascents"]
                .as_u64()
                .expect("a revision counts its ascent")
        })
        .collect::<Vec<_>>();

    assert!(
        build_ascents.len() > 1,
        "a recursive return climbs more than one round; saw {build_ascents:?} of {} return revisions in total",
        defined.len()
    );
    // `ascents` counts strict ascents since the activation's last rebase, so it
    // is monotone within an epoch and starts over at the next one. A revision
    // whose counter did not climb is therefore not a violation but an epoch
    // boundary, and the claim to check is that each epoch climbs from one.
    for epoch in ascent_epochs(&build_ascents) {
        assert_eq!(
            epoch.first().copied(),
            Some(1),
            "an epoch's first revision is its first ascent: {epoch:?} of {build_ascents:?}"
        );
        assert!(
            epoch.windows(2).all(|pair| pair[0] < pair[1]),
            "the ascent counter only climbs within an epoch: {epoch:?} of {build_ascents:?}"
        );
    }

    let folded = trace.events_named(&["fz", "compiler2", "type", "clash_folded"]);
    assert_eq!(folded.len(), 1, "the stream shows the one fold that ended the ladder");
    let fold = &folded[0];
    assert_eq!(fold.metadata["kind"], "cycle", "the tuple came back to its ancestor");
    assert!(
        matches!(fold.metadata["site"].as_str(), Some("return" | "evidence")),
        "the event names the site that folded: {}",
        fold.metadata
    );
    assert!(fold.metadata["path"].is_string() && fold.metadata["function_id"].is_u64());
    assert!(fold.measurements["ancestor_depth"].is_u64() && fold.measurements["path_len"].is_u64());
}

/// Splits one activation's ascent counters into epochs. The counter resets to
/// zero when the activation is rebased and starts climbing again, so a value
/// that does not exceed its predecessor opens a new epoch rather than breaking
/// monotonicity.
fn ascent_epochs(ascents: &[u64]) -> Vec<Vec<u64>> {
    let mut epochs: Vec<Vec<u64>> = Vec::new();
    for ascent in ascents {
        match epochs.last_mut() {
            Some(epoch) if epoch.last().is_some_and(|last| *last < *ascent) => epoch.push(*ascent),
            _ => epochs.push(vec![*ascent]),
        }
    }
    epochs
}

/// The claims that feed the return ascent travel with it: an activation's
/// analysis is the round that produced the evidence, and a callsite is the
/// edge that carries a callee's return back to its caller and wakes the next
/// round. Both already had a semantic projection; the public stream shows it.
#[test]
fn jsonl_emits_the_claims_behind_a_return_ascent() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(ASCENDING_RETURN_SOURCE);

    let analyses = trace.events_named(&["fz", "compiler2", "activation_analysis", "defined"]);
    assert!(
        !analyses.is_empty(),
        "every return ascent has an analysis that produced it"
    );
    assert!(
        analyses.iter().all(|event| {
            event.metadata["activation"]["function_id"].is_u64()
                && event.semantic["reachable_clauses"].is_u64()
                && event.semantic["callsites"].is_u64()
                && event.semantic["values"].is_u64()
        }),
        "an analysis names its activation and the size of what it found"
    );

    let callsites = trace.events_named(&["fz", "compiler2", "callsite", "defined"]);
    assert!(!callsites.is_empty(), "a program that calls a function publishes edges");
    assert!(
        callsites.iter().all(|event| {
            event.metadata["callsite"]["callsite"].is_u64()
                && event.metadata["callsite"]["function_id"].is_u64()
                && event.semantic.is_object()
        }),
        "an edge names the callsite inside its activation and renders its resolution"
    );
}

/// An analysis reports how much of the dispatch plans it runs its types
/// answered, so a trace shows the saving without reading the lowered code: a
/// `case` over a boolean has one test left to ask and cannot fail.
#[test]
fn jsonl_counts_the_tests_and_fails_an_analysis_trimmed() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(
        "def main() do\n  case Enum.at([1, 2], 0) == 1 do\n    true -> :one\n    false -> :other\n  end\nend\n",
    );

    let analyses = trace.events_named(&["fz", "compiler2", "activation_analysis", "defined"]);
    assert!(
        analyses
            .iter()
            .all(|event| event.semantic["trimmed_tests"].is_u64() && event.semantic["removed_fails"].is_u64()),
        "every analysis reports both counts"
    );
    assert!(
        analyses.iter().any(|event| {
            event.semantic["trimmed_tests"].as_u64() == Some(1) && event.semantic["removed_fails"].as_u64() == Some(1)
        }),
        "the boolean `case` loses its second test and its miss"
    );
}

/// A function whose clauses are told apart by a field of a tuple loses the
/// questions its caller's argument already answers, in the plan that selects
/// its clause.
#[test]
fn jsonl_counts_the_function_clause_tests_an_analysis_trimmed() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(
        "def unwrap({v, false}), do: v\ndef unwrap({v, true}), do: v + 1\ndef main(), do: unwrap({length([1, 2]), Enum.at([1, 2], 0) == 1})\n",
    );

    let analyses = trace.events_named(&["fz", "compiler2", "activation_analysis", "defined"]);
    assert!(
        analyses.iter().any(|event| {
            event.semantic["trimmed_tests"].as_u64() == Some(2) && event.semantic["removed_fails"].as_u64() == Some(1)
        }),
        "unwrap/1 loses its pair test and its `true` test, and its miss"
    );
}

#[test]
fn a_scheduler_sleep_renders_its_wait_in_nanoseconds() {
    let telemetry = ConfiguredTelemetry::new();
    let (buf, writer) = vec_writer();
    JsonlBackend::new_writer(writer).install(&telemetry);
    telemetry.raw_event1(&fz_runtime::telemetry::SCHEDULER_SLEPT, &Duration::from_millis(10));
    drop(telemetry);
    let log = String::from_utf8(buf.borrow().clone()).unwrap();
    let events = log
        .lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(events.len(), 1, "one sleep is one record: {log}");
    assert_eq!(events[0]["metadata"]["wait_ns"], 10_000_000);
}

#[test]
fn process_exited_names_how_the_process_ended() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission, RunFailure};

    for ((source, class), jit) in [
        ("def main(), do: 0\n", "normal"),
        ("def main(), do: raise(\"boom\")\n", "error"),
    ]
    .into_iter()
    .flat_map(|case| [(case, false), (case, true)])
    {
        let (buf, writer) = vec_writer();
        let tel = ConfiguredTelemetry::new();
        JsonlBackend::new_writer(writer).install(&tel);
        let dbg = crate::exec::runtime::DbgCapture::new();
        let mut compiler = Compiler2::new(tel);
        compiler.set_output(dbg.sink());
        compiler.submit_code(CodeSubmission {
            name: Some("process_exited_failed.fz".into()),
            text: source.into(),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        let main_failed = if jit {
            compiler.run_root_jit(root).map(|_| ())
        } else {
            compiler.run_root_interp(root).map(|_| ())
        }
        .is_err_and(|failure| failure == RunFailure::MainFailed);
        assert_eq!(main_failed, class == "error", "jit: {jit}");
        drop(compiler);
        let expected_faults: &[&str] = if class == "error" {
            &["** (RuntimeError) boom"]
        } else {
            &[]
        };
        assert_eq!(dbg.faults(), expected_faults, "jit: {jit}: the failure line");

        let output = String::from_utf8(buf.borrow().clone()).unwrap();
        let exited = output
            .lines()
            .find(|line| line.contains("\"process_exited\""))
            .expect("the main process exits through the exit event");
        assert!(
            exited.contains(&format!("\"exit\":\"{class}\"")),
            "the exit event carries `exit: {class}` (jit: {jit}): {exited}"
        );
    }
}

#[test]
fn an_activation_that_entered_a_cycle_names_the_entry_in_its_identity() {
    use crate::compiler2::{ActivationKey, FunctionId, RootId, Types};
    let mut types = Types::new();
    let int = types.int();
    let arrow = types.arrow(&[int], int);
    let own = ActivationKey {
        root: RootId::for_test(0),
        function: FunctionId::from_coordinate(1),
        arrow,
        seat: None,
    };
    let entered = ActivationKey {
        seat: Some(crate::compiler2::CycleSeat {
            entry: (FunctionId::from_coordinate(2), arrow),
            supplied: crate::compiler2::SuppliedSlots::from_slots([0, 2]),
        }),
        ..own
    };

    let (mut plain, mut nested) = (String::new(), String::new());
    write_activation_key(&mut plain, &own);
    write_activation_key(&mut nested, &entered);

    assert!(
        !plain.contains("cycle_entry"),
        "an activation nobody entered names no entry: {plain}"
    );
    assert_eq!(
        nested,
        format!(
            "{plain},\"cycle_entry\":{{\"function_id\":2,\"arrow\":{},\"supplied\":5}}",
            arrow.as_u32()
        ),
        "the entry and the slots the cycle supplies are a nested identity beside the activation's own"
    );
}

const STACK_CYCLE_SOURCE: &str = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, acc, s), do: push_a(rest, acc, s)
  def scan(<<1, rest::binary>>, acc, s), do: push_b(rest, acc, s)
  def scan(<<2, rest::binary>>, acc, [:a, :m | s]), do: scan(rest, :lists.reverse(acc), s)
  def scan(<<3, rest::binary>>, acc, [:b, :n | s]), do: scan(rest, :lists.reverse(acc), s)
  def scan(<<>>, _, [:a, :n | _]), do: :mixed
  def scan(<<>>, _, _), do: :done
  def push_a(rest, acc, s), do: scan(rest, [1 | acc], [:a, :m | s])
  def push_b(rest, acc, s), do: scan(rest, [2 | acc], [:b, :n | s])
end

def main(), do: Frames.scan(<<0, 1, 3>>, [], [])
"#;

/// A refused seed's projection names the operand the solver could not label:
/// the call holding it, the path to it through that call's arguments, and the
/// value seen there. Here the frame `scan` pushes saves what `box/1` returns,
/// a call the solver does not follow to a function that declares no contract.
#[test]
fn a_refused_stack_seed_names_its_operand_in_public_json() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(
        r#"defmodule Frames do
  def scan(<<0, rest::binary>>, s), do: scan(rest, [box(1) | s])
  def scan(<<1, rest::binary>>, [_ | s]), do: scan(rest, s)
  def scan(<<>>, _), do: :done
  def box(x), do: {x}
end
def main(), do: Frames.scan(<<0, 1>>, [])
"#,
    );
    let seeds = trace.events_named(&["fz", "compiler2", "stack_seed", "solved"]);
    let refused = seeds
        .iter()
        .map(|seed| &seed.semantic)
        .filter(|seed| !seed["refusal"].is_null())
        .collect::<Vec<_>>();
    let [refused] = refused.as_slice() else {
        panic!("one seed is refused: {refused:?}");
    };
    assert_eq!(refused["refusal"], "UnsupportedFiniteOperand", "{refused}");
    let operand = &refused["operand"];
    assert_eq!(
        (&operand["place"], &operand["path"], &operand["value"]),
        (
            &serde_json::json!("call"),
            &serde_json::json!([1, 0]),
            &serde_json::json!("Opaque")
        ),
        "the stack argument's first pushed cell holds a value the solver does not follow: {operand}"
    );
    assert!(
        operand["function_id"].is_u64() && operand["entry"].is_u64(),
        "{operand}"
    );
}

/// The stack solver's decisions reach the public stream as parseable JSON: the
/// family's carriers, each solved seed with its refusal and the facts it still
/// awaits, each re-solved route's links and receiver stacks, and the rows a
/// receiver splits into. The cycle calls `:lists.reverse`, so its first solve
/// awaits that module's interface and a later one solves cleanly.
#[test]
fn stack_solver_decisions_are_public_json() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(STACK_CYCLE_SOURCE);

    let families = trace.events_named(&["fz", "compiler2", "stack_family", "defined"]);
    assert_eq!(families.len(), 3, "one family definition per member");
    for family in &families {
        let carriers = family.semantic["carriers"].as_array().expect("carriers");
        assert_eq!(carriers.len(), 3, "{carriers:?}");
        assert!(
            carriers
                .iter()
                .all(|carrier| carrier["argument"] == 2 && carrier["function_id"].is_u64()),
            "every member carries its stack in its third argument: {carriers:?}"
        );
    }

    let seeds = trace.events_named(&["fz", "compiler2", "stack_seed", "solved"]);
    let first = seeds.first().expect("a seed is solved").semantic.clone();
    assert_eq!(first["seed"], serde_json::json!(["binary", "[]", "[]"]));
    assert!(
        first["awaiting"]
            .as_array()
            .expect("awaiting")
            .iter()
            .any(|fact| fact["kind"] == "ModuleInterface"),
        "the first solve awaits a module interface: {first}"
    );
    let last = &seeds.last().expect("a seed is solved").semantic;
    assert_eq!(
        (&last["refusal"], &last["awaiting"]),
        (&serde_json::Value::Null, &serde_json::json!([])),
        "{last}"
    );

    let routes = trace.events_named(&["fz", "compiler2", "stack_routes", "solved"]);
    assert!(!routes.is_empty(), "a route is solved");
    for route in &routes {
        assert!(
            route.metadata["activation"]["function_id"].is_u64(),
            "{}",
            route.metadata
        );
        assert!(route.semantic["links"].is_u64(), "{}", route.semantic);
        assert!(
            route.semantic["refusal"].is_null(),
            "this cycle's routes are solved without a refusal: {}",
            route.semantic
        );
        for receiver in route.semantic["receivers"].as_array().expect("receivers") {
            assert!(receiver["function_id"].is_u64(), "{receiver}");
            assert!(
                receiver["stacks"]
                    .as_array()
                    .expect("stacks")
                    .iter()
                    .all(|stack| stack.is_string()),
                "{receiver}"
            );
        }
    }

    let splits = trace.events_named(&["fz", "compiler2", "stack_receiver", "split"]);
    assert!(!splits.is_empty(), "a receiver splits its rows");
    for split in &splits {
        let rows = split.semantic["rows"].as_array().expect("rows");
        assert!(
            rows.iter()
                .all(|row| row.as_array().is_some_and(|row| row.iter().all(|ty| ty.is_string()))),
            "{rows:?}"
        );
    }
}

const OBJECT_DECODER_SOURCE: &str = r#"defmodule D do
  def decode(bin), do: value(bin, [], [:top])

  def value(<<"[", rest::bits>>, acc, stack), do: value(rest, [], [:array, acc | stack])
  def value(<<"{", rest::bits>>, acc, stack), do: key(rest, [], [:object, acc | stack])
  def value(<<"1", rest::bits>>, acc, stack), do: continue(rest, acc, stack, 1)

  def key(<<"k", rest::bits>>, acc, stack), do: value(rest, acc, ["k" | stack])

  def continue(rest, acc, [:top], value), do: {value, acc, rest}
  def continue(rest, acc, [:array | _] = stack, value), do: array_push(rest, acc, stack, value)
  def continue(rest, acc, [key | stack], value), do: object_push(rest, acc, stack, value, key)

  def array_push(<<",", rest::bits>>, acc, stack, value), do: value(rest, [value | acc], stack)

  def array_push(<<"]", rest::bits>>, acc, [_, old | stack], value),
    do: continue(rest, old, stack, :lists.reverse([value | acc]))

  def object_push(<<",", rest::bits>>, acc, stack, value, key), do: key(rest, [{{key}, value} | acc], stack)

  def object_push(<<"}", rest::bits>>, acc, [_, old | stack], value, key),
    do: continue(rest, old, stack, :maps.from_list([{{key}, value} | acc]))
end

def main(), do: D.decode("[1,{k1},[1]]")
"#;

/// A dropped stack root reaches the public stream with the function its solve
/// started from, the decline's reason, and the label the decline names.
#[test]
fn a_dropped_stack_root_is_public_json() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(OBJECT_DECODER_SOURCE);
    let dropped = trace.events_named(&["fz", "compiler2", "stack_root", "dropped"]);
    assert!(!dropped.is_empty(), "the object frames' roots are dropped");
    for drop in &dropped {
        assert!(drop.metadata["function_id"].is_u64(), "{}", drop.metadata);
        assert_eq!(
            drop.semantic,
            serde_json::json!({"reason": "unsupported", "label": "site", "site": "FromList"})
        );
    }
}

const IMPROPER_ARRAY_SOURCE: &str = r#"defmodule D do
  def decode(bin), do: value(bin, [], [:top])

  def value(<<"[", rest::bits>>, acc, stack), do: value(rest, :none, [:array, acc | stack])
  def value(<<"1", rest::bits>>, acc, stack), do: continue(rest, acc, stack, 1)

  def continue(rest, acc, [:top], value), do: {value, acc, rest}
  def continue(rest, acc, [:array | _] = stack, value), do: array_push(rest, acc, stack, value)

  def array_push(<<",", rest::bits>>, acc, stack, value), do: value(rest, [value | acc], stack)

  def array_push(<<"]", rest::bits>>, acc, [_, old | stack], value),
    do: continue(rest, old, stack, :lists.reverse([value | acc]))
end

def main(), do: D.decode("1")
"#;

/// A list operation that meets an operand it cannot read names what it met.
/// Each array here starts its accumulator at `:none`, so the list reversed at
/// `]` may end in that atom, and the drop says the reversal met a ground leaf.
#[test]
fn a_dropped_stack_root_names_the_leaf_its_operation_met() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(IMPROPER_ARRAY_SOURCE);
    let dropped = trace.events_named(&["fz", "compiler2", "stack_root", "dropped"]);
    assert!(!dropped.is_empty(), "the reversal's roots are dropped");
    for drop in &dropped {
        assert_eq!(
            drop.semantic,
            serde_json::json!({"reason": "unexpected_leaf", "leaf": "ground", "label": "site", "site": "Reverse"})
        );
    }
}

/// A receiver split explains each input row it keeps as it is: against every
/// route product it compared, why the product's stack and each partition
/// cannot absorb the actual stack with its compilation evidence (`null` when
/// it can), and the first other column the product's domains do not cover.
/// The object decoder keeps rows its routes were compared with, so the
/// explanation is there to read.
#[test]
fn a_receiver_split_explains_the_rows_it_keeps() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(OBJECT_DECODER_SOURCE);
    let splits = trace.events_named(&["fz", "compiler2", "stack_receiver", "split"]);
    let kept = splits
        .iter()
        .flat_map(|split| split.semantic["kept"].as_array().expect("kept rows").clone())
        .collect::<Vec<_>>();
    assert!(
        kept.iter().any(|row| !row["against"].as_array().unwrap().is_empty()),
        "a kept row was compared with a route product: {kept:?}"
    );
    let relation_holds = |refusal: &serde_json::Value| {
        refusal.is_null()
            || ["not_subtype", "free_variables", "closure_literal", "arrow_evidence"]
                .contains(&refusal.as_str().expect("a refusal's name"))
    };
    for row in &kept {
        assert!(row["input"].is_u64(), "{row}");
        for product in row["against"].as_array().unwrap() {
            assert!(relation_holds(&product["stack"]), "{product}");
            assert!(
                product["partitions"].as_array().unwrap().iter().all(relation_holds),
                "{product}"
            );
            assert!(
                product["blocking_column"].is_null() || product["blocking_column"].is_u64(),
                "{product}"
            );
        }
    }
}

/// Each data solve reports the equations it hands the kernel to solve
/// together: how many there are, and how many are of each node kind. The
/// object decoder's surviving roots are solved, so a solve is reported, and
/// its kinds account for every equation.
#[test]
fn a_data_solve_reports_the_equations_it_hands_the_kernel() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(OBJECT_DECODER_SOURCE);
    let solving = trace.events_named(&["fz", "compiler2", "stack_data", "solving"]);
    assert!(!solving.is_empty(), "the decoder's stack data is solved");
    for solve in &solving {
        let equations = solve.semantic["equations"].as_u64().expect("an equation count");
        let kinds = solve.semantic["kinds"].as_object().expect("the node kinds");
        assert!(equations > 0, "{}", solve.semantic);
        assert_eq!(
            kinds.values().map(|count| count.as_u64().unwrap()).sum::<u64>(),
            equations,
            "{}",
            solve.semantic
        );
    }
}

/// A declined evidence fold reaches the public stream with its site, the
/// column, both types as the kernel displays them, and the kernel's reason.
#[test]
fn a_declined_clash_fold_is_public_json() {
    let trace = crate::telemetry::public_trace::PublicTrace::compile(
        "def wrap(x, 0), do: x\ndef wrap(x, n), do: wrap({x}, n - 1)\ndef main(), do: wrap(1, 3)\n",
    );
    let declines = trace.events_named(&["fz", "compiler2", "type", "clash_declined"]);
    assert!(
        declines.iter().any(|decline| decline.semantic
            == serde_json::json!({
                "site": "standing",
                "column": 0,
                "joined": "int",
                "offered": "{int}",
                "reason": "no_constructors",
            })
            && decline.metadata["activation"]["function_id"].is_u64()),
        "the first wrap is declined against a bare int at the standing row: {:#?}",
        declines.iter().map(|decline| &decline.semantic).collect::<Vec<_>>()
    );
}
