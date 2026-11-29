use super::*;
use crate::any_value::{
    AnyValueRef, ContinuationShape, NIL_ATOM_ID, Stored, ValueKind, closure_addr_from_tagged, continuation_word_slot,
    map_addr_from_tagged,
};
use crate::exec_ctx::ExecCtx;
use crate::handler_stack::Innermost;
use crate::handler_stack::handler_stack_test::push_template;
use crate::heap::{Schema, SchemaRegistry};
use crate::process::{ClosureRef, ExitClass};
use std::cell::RefCell;
use std::rc::Rc;
use std::slice;

fn with_process<R>(f: impl FnOnce(&mut Process) -> R) -> R {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    process.pid = crate::sched_core::MAIN_PID;
    // A linked module seeds the reserved atom ids first; this bare process does not.
    for reserved in ["nil", "true", "false"] {
        process.node.intern_atom(reserved);
    }
    f(&mut process)
}

/// Registers the struct of the exception `module` with its `fields` and the
/// mark every exception carries, as a program does before it raises one.
fn declare(process: &Process, module: &str, fields: &[&str]) {
    let module = crate::module_name::ModuleName::from_atom_name(module).expect("a module's atom");
    let fields = ["__exception__"].iter().chain(fields).map(|field| field.to_string());
    process
        .heap
        .register_schema(crate::heap::Schema::named_struct(module, fields));
}

fn declare_undefined_call_exceptions(process: &Process) {
    declare(process, "Elixir.ArgumentError", &["message"]);
    declare(
        process,
        "Elixir.UndefinedFunctionError",
        &["module", "function", "arity", "reason", "message"],
    );
}

fn atom(process: &Process, name: &str) -> AnyValue {
    AnyValue::atom(process.node.intern_atom(name))
}

fn binary(process: &mut Process, text: &str) -> AnyValue {
    process.heap.alloc_bitstring(text.as_bytes(), 8 * text.len() as u64)
}

fn map(process: &mut Process, entries: &[(&str, AnyValue)]) -> AnyValue {
    let slots: Vec<_> = entries
        .iter()
        .map(|(key, value)| (atom(process, key), *value))
        .collect();
    let bits = process.heap.alloc_map_slots(&slots);
    let addr = map_addr_from_tagged(bits).expect("map addr");
    AnyValue::from_ref(AnyValueRef::from_heap_object(ValueKind::MAP, addr).expect("map ref")).expect("map value")
}

fn exception(process: &mut Process, name: &str, message: &str) -> AnyValue {
    let name = atom(process, name);
    let flag = atom(process, "true");
    let message = binary(process, message);
    map(
        process,
        &[("__struct__", name), ("__exception__", flag), ("message", message)],
    )
}

fn line(process: &mut Process, kind: RaiseKind, value: AnyValue) -> Option<String> {
    failure_line(process, kind, value, true)
}

/// `fz_panic` called as compiled code calls it: with the value's word and kind.
fn panic_with(process: &mut Process, value: AnyValue) {
    let Stored { word, kind } = Stored::of(value);
    fz_panic(process, word, kind);
}

fn error_line(process: &mut Process, value: AnyValue) -> String {
    line(process, RaiseKind::Error, value).expect("an error always has a line")
}

#[test]
fn an_exception_prints_its_name_and_message() {
    with_process(|process| {
        let value = exception(process, "Elixir.ArgumentError", "bad");
        assert_eq!(error_line(process, value), "** (ArgumentError) bad");
    });
}

#[test]
fn a_value_that_is_not_an_exception_prints_as_an_erlang_error() {
    with_process(|process| {
        let reason = atom(process, "badarg");
        assert_eq!(error_line(process, reason), "** (ErlangError) Erlang error: :badarg");
        let text = binary(process, "boom");
        assert_eq!(error_line(process, text), "** (ErlangError) Erlang error: \"boom\"");
    });
}

/// A struct is a map too, so a struct flagged `__exception__: true` is judged
/// an exception by the same reading of its keys.
#[test]
fn a_struct_flagged_as_an_exception_is_one() {
    with_process(|process| {
        let schema = process.heap.register_schema(Schema::named_struct(
            crate::module_name::ModuleName::from_segments(vec!["Overdrawn".to_string()]),
            ["__exception__".to_string(), "message".to_string()],
        ));
        let flag = atom(process, "true");
        let message = binary(process, "balance would be -5");
        let object = process.heap.alloc_struct(schema);
        unsafe {
            process.heap.write_field(object, 0, flag);
            process.heap.write_field(object, 1, message);
        }
        let value = AnyValue::from_ref(AnyValueRef::from_heap_object(ValueKind::STRUCT, object).expect("struct ref"))
            .expect("struct value");
        assert_eq!(exception_name(process, value), Some(atom(process, "Elixir.Overdrawn")));
        assert_eq!(error_line(process, value), "** (Overdrawn) balance would be -5");
    });
}

#[test]
fn a_struct_shaped_map_without_the_exception_flag_is_not_an_exception() {
    with_process(|process| {
        let name = atom(process, "Elixir.ArgumentError");
        let message = binary(process, "bad");
        let value = map(process, &[("__struct__", name), ("message", message)]);
        let line = error_line(process, value);
        assert!(
            line.starts_with("** (ErlangError) Erlang error: %{"),
            "only a map flagged __exception__: true names an exception: {line}"
        );
    });
}

unsafe extern "C" fn recording_sink(context: *mut (), _output: *const (), line: *const u8, len: usize) {
    let lines = unsafe { &mut *(context as *mut Vec<String>) };
    let line = unsafe { slice::from_raw_parts(line, len) };
    lines.push(String::from_utf8_lossy(line).into_owned());
}

#[test]
fn a_panic_hands_its_line_to_the_fault_sink_marks_the_process_failed_and_returns() {
    with_process(|process| {
        let mut lines: Vec<String> = Vec::new();
        let mut ctx = ExecCtx {
            scheduler: &mut lines as *mut Vec<String> as *mut (),
            fault: Some(recording_sink),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        let value = exception(process, "Elixir.RuntimeError", "boom");
        assert!(!process.ended_in_failure(), "a fresh process has not failed");

        panic_with(process, value);

        assert!(process.ended_in_failure(), "the panic marks the process failed");
        assert_eq!(
            lines,
            ["** (RuntimeError) boom"],
            "the sink receives exactly one line, without a newline"
        );
    });
}

/// A handler template: the one-ref continuation image compiled code copies
/// into a handler record. Compiled code puts the outer continuation, a closure,
/// in its ref word; these tests never resume it, so `nil` stands in for it.
fn handler_template(process: &mut Process) -> ClosureRef {
    let shape = ContinuationShape {
        words: 1,
        refs: 1,
        pairs: 0,
    };
    let closure = closure_addr_from_tagged(process.heap.alloc_continuation_slots(shape)).expect("a closure");
    unsafe { continuation_word_slot(closure, 0).write(AnyValueRef::atom(NIL_ATOM_ID).raw_word()) };
    ClosureRef::new(AnyValueRef::from_heap_object(ValueKind::CLOSURE, closure).expect("a closure ref"))
}

/// Push the record compiled code writes for a handler whose image is `template`.
fn push_compiled(process: &mut Process, template: ClosureRef) -> *mut u8 {
    push_template(
        &mut process.handlers,
        template.as_ref().closure_addr().expect("a closure ref"),
    )
}

/// What a delivered handler holds at `index`: its outer continuation, then the
/// arguments the raise delivered, each a stored pair.
fn capture(closure: *mut u8, index: usize) -> AnyValue {
    unsafe {
        if index == 0 {
            let word = continuation_word_slot(closure, 0).read();
            return AnyValue::from_ref(AnyValueRef::from_raw_word(word).expect("a ref word")).expect("a value");
        }
        let at = 1 + 2 * (index - 1);
        let word = continuation_word_slot(closure, at).read();
        let kind = continuation_word_slot(closure, at + 1).read();
        Stored { word, kind }.value("delivered argument")
    }
}

#[derive(Default)]
struct Observed {
    lines: Vec<String>,
    raises: Vec<(String, String, usize)>,
}

unsafe extern "C" fn observing_sink(context: *mut (), _output: *const (), line: *const u8, len: usize) {
    let observed = unsafe { &mut *(context as *mut Observed) };
    let line = unsafe { slice::from_raw_parts(line, len) };
    observed.lines.push(String::from_utf8_lossy(line).into_owned());
}

unsafe extern "C" fn observing_raise(
    context: *mut (),
    kind: *const u8,
    kind_len: usize,
    name: *const u8,
    name_len: usize,
    depth: usize,
    _stack_bytes: usize,
) {
    let observed = unsafe { &mut *(context as *mut Observed) };
    let text = |ptr, len| String::from_utf8_lossy(unsafe { slice::from_raw_parts(ptr, len) }).into_owned();
    observed
        .raises
        .push((text(kind, kind_len), text(name, name_len), depth));
}

fn with_observed_process<R>(f: impl FnOnce(&mut Process, &mut Observed) -> R) -> R {
    with_process(|process| {
        let mut observed = Observed::default();
        let mut ctx = ExecCtx {
            scheduler: &mut observed as *mut Observed as *mut (),
            fault: Some(observing_sink),
            raise: Some(observing_raise),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        f(process, &mut observed)
    })
}

#[test]
fn a_panic_under_a_compiled_handler_delivers_the_handler_with_kind_value_and_name() {
    with_observed_process(|process, observed| {
        let template = handler_template(process);
        push_compiled(process, template);
        let value = exception(process, "Elixir.RuntimeError", "boom");

        panic_with(process, value);

        assert!(!process.ended_in_failure(), "a caught raise is not a failure");
        assert!(
            process.handlers.depth() == 0,
            "the handler is consumed by the raise it catches"
        );
        assert_eq!(process.counters.raises_delivered, 1);
        assert!(observed.lines.is_empty(), "nothing is printed for a caught raise");
        let handler = process
            .delivered
            .expect("the handler is what the quantum resumes")
            .as_ref()
            .closure_addr()
            .expect("a closure ref");
        assert!(process.runnable.is_none(), "nothing is queued for the scheduler");
        assert_ne!(
            handler,
            template.as_ref().closure_addr().expect("a closure ref"),
            "the template itself is untouched"
        );
        assert_eq!(
            capture(handler, 0),
            AnyValue::nil_atom(),
            "the outer continuation comes first"
        );
        assert_eq!(capture(handler, 1), atom(process, "error"));
        assert_eq!(capture(handler, 2), value);
        assert_eq!(
            capture(handler, 3),
            value,
            "a raise with no reason of its own carries the raised value"
        );
        assert_eq!(capture(handler, 4), atom(process, "Elixir.RuntimeError"));
        assert_eq!(
            observed.raises,
            [("error".to_string(), "Elixir.RuntimeError".to_string(), 1)]
        );
    });
}

#[test]
fn a_panic_under_an_interpreter_handler_leaves_the_raise_for_the_interpreter_to_read() {
    with_observed_process(|process, observed| {
        process.push_interpreter_handler();
        let value = atom(process, "boom");

        panic_with(process, value);

        assert!(!process.ended_in_failure());
        assert!(process.handlers.depth() == 0);
        assert!(
            process.runnable_closure().is_none(),
            "the interpreter owns its own frames"
        );
        let raised = process
            .raised
            .as_deref()
            .copied()
            .expect("the raise waits in the process");
        assert_eq!(raised.kind.value("kind"), atom(process, "error"));
        assert_eq!(raised.value.value("value"), value);
        assert_eq!(
            raised.name.value("name"),
            AnyValue::nil_atom(),
            "a value that is not an exception has no name"
        );
        assert_eq!(process.counters.raises_delivered, 1);
        assert_eq!(observed.raises, [("error".to_string(), String::new(), 1)]);
    });
}

#[test]
fn a_panic_reaches_the_innermost_handler_and_leaves_the_outer_one_in_place() {
    with_observed_process(|process, observed| {
        let outer = handler_template(process);
        push_compiled(process, outer);
        process.push_interpreter_handler();
        let value = exception(process, "Elixir.KeyError", "key :a not found");

        panic_with(process, value);

        assert_eq!(process.handlers.depth(), 1);
        assert!(matches!(process.handlers.innermost(), Some(Innermost::Compiled(_))));
        assert!(
            process.raised.is_some(),
            "the interpreter marker, innermost, took the raise"
        );
        assert_eq!(
            observed.raises,
            [("error".to_string(), "Elixir.KeyError".to_string(), 2)]
        );
    });
}

#[test]
fn a_panic_without_a_handler_is_reported_at_depth_zero_and_still_fails_the_process() {
    with_observed_process(|process, observed| {
        let value = exception(process, "Elixir.RuntimeError", "boom");

        panic_with(process, value);

        assert!(process.ended_in_failure());
        assert_eq!(process.counters.raises_delivered, 0);
        assert_eq!(observed.lines, ["** (RuntimeError) boom"]);
        assert_eq!(
            observed.raises,
            [("error".to_string(), "Elixir.RuntimeError".to_string(), 0)]
        );
    });
}

#[test]
fn a_panic_reports_nothing_when_the_context_does_not_observe_raises() {
    with_process(|process| {
        let mut lines: Vec<String> = Vec::new();
        let mut ctx = ExecCtx {
            scheduler: &mut lines as *mut Vec<String> as *mut (),
            fault: Some(recording_sink),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        process.push_interpreter_handler();
        let value = atom(process, "boom");

        panic_with(process, value);

        assert!(process.raised.is_some());
        assert!(lines.is_empty());
    });
}

/// A two-tuple `{first, second}`, as a value.
fn pair(process: &mut Process, first: AnyValue, second: AnyValue) -> AnyValue {
    let schema = process.heap.register_schema(Schema::tuple_of_arity(2));
    let tuple = process.heap.alloc_struct(schema);
    for (index, field) in [first, second].into_iter().enumerate() {
        unsafe { process.heap.write_field(tuple, index, field) };
    }
    AnyValue::heap_ptr(tuple, ValueKind::STRUCT)
}

/// Raise `value` through `raise` with a closure handler installed and return
/// what the handler was delivered as its kind and value.
fn delivered_by(
    process: &mut Process,
    value: AnyValue,
    raise: impl FnOnce(*mut Process, u64, u64),
) -> (AnyValue, AnyValue) {
    let template = handler_template(process);
    push_compiled(process, template);
    let Stored { word, kind } = Stored::of(value);

    raise(process, word, kind);

    let handler = process
        .delivered
        .expect("the handler was delivered")
        .as_ref()
        .closure_addr()
        .expect("a closure ref");
    (capture(handler, 1), capture(handler, 2))
}

#[test]
fn a_throw_delivers_kind_throw_and_an_exit_delivers_kind_exit() {
    with_observed_process(|process, observed| {
        let ball = atom(process, "ball");
        let (kind, value) = delivered_by(process, ball, |process, word, kind| fz_throw(process, word, kind));
        assert_eq!((kind, value), (atom(process, "throw"), ball));

        let reason = atom(process, "gone");
        let (kind, value) = delivered_by(process, reason, |process, word, kind| fz_exit(process, word, kind));
        assert_eq!((kind, value), (atom(process, "exit"), reason));

        assert!(!process.ended_in_failure(), "a caught throw or exit is not a failure");
        assert!(observed.lines.is_empty());
    });
}

#[test]
fn a_thrown_or_exited_number_reaches_its_handler_as_itself() {
    with_observed_process(|process, _| {
        let (_, value) = delivered_by(process, AnyValue::int(41), |process, word, kind| {
            fz_throw(process, word, kind)
        });
        assert_eq!(value, AnyValue::int(41));

        let (_, value) = delivered_by(process, AnyValue::float(2.5), |process, word, kind| {
            fz_exit(process, word, kind)
        });
        assert_eq!(value, AnyValue::float(2.5));
    });
}

#[test]
#[should_panic(expected = "a collection ran between a raise and its handler")]
fn a_collection_between_a_raise_and_its_handler_fails_loudly() {
    with_observed_process(|process, _| {
        process.push_interpreter_handler();
        let value = atom(process, "boom");
        panic_with(process, value);
        assert!(process.raised.is_some());

        drop(process.collect(&mut []));
    });
}

#[test]
fn a_raise_event_carries_the_kind_text_with_no_exception_name_for_a_throw_or_an_exit() {
    with_observed_process(|process, observed| {
        let raises: [extern "C" fn(*mut Process, u64, u64); 3] = [fz_panic, fz_throw, fz_exit];
        for raise in raises {
            let value = atom(process, "v");
            delivered_by(process, value, |process, word, kind| raise(process, word, kind));
        }
        assert_eq!(
            observed.raises,
            [
                ("error".to_string(), String::new(), 1),
                ("throw".to_string(), String::new(), 1),
                ("exit".to_string(), String::new(), 1),
            ]
        );
    });
}

#[test]
fn a_reraise_continues_with_the_kind_it_was_delivered() {
    with_observed_process(|process, observed| {
        for kind in ["error", "throw", "exit"] {
            let value = atom(process, "v");
            let kind_ref = atom(process, kind).ref_word();
            let (delivered_kind, delivered_value) = delivered_by(process, value, |process, word, kind| {
                fz_reraise(process, kind_ref.raw_word(), word, kind, word, kind)
            });
            assert_eq!((delivered_kind, delivered_value), (atom(process, kind), value));
        }
        assert_eq!(
            observed.raises,
            [
                ("error".to_string(), String::new(), 1),
                ("throw".to_string(), String::new(), 1),
                ("exit".to_string(), String::new(), 1),
            ]
        );
        assert!(
            !process.ended_in_failure(),
            "a re-raise a handler takes is not a failure"
        );
    });
}

#[test]
fn a_reraise_nothing_handles_fails_the_process_like_the_original_raise() {
    with_observed_process(|process, observed| {
        let ball = pair(process, atom(process, "ball"), AnyValue::int(1));
        let Stored { word, kind } = Stored::of(ball);
        let kind_ref = atom(process, "throw").ref_word();

        fz_reraise(process, kind_ref.raw_word(), word, kind, word, kind);

        assert!(process.ended_in_failure());
        assert_eq!(observed.lines, ["** (throw) {:ball, 1}"]);
    });
}

#[test]
#[should_panic(expected = "fz_reraise: the kind")]
fn a_reraise_of_a_kind_the_runtime_never_delivered_is_an_invariant_violation() {
    with_observed_process(|process, _| {
        let value = Stored::of(atom(process, "v"));
        let bogus = atom(process, "bogus");
        reraise(process, bogus, value, value);
    });
}

#[test]
fn an_uncaught_throw_prints_its_value_and_ends_the_process_with_status_1() {
    with_observed_process(|process, observed| {
        let ball = pair(process, atom(process, "ball"), AnyValue::int(1));
        let Stored { word, kind } = Stored::of(ball);

        fz_throw(process, word, kind);

        assert!(process.ended_in_failure());
        assert_eq!(process.exit_status(), 1);
        assert_eq!(observed.lines, ["** (throw) {:ball, 1}"]);
        assert_eq!(observed.raises, [("throw".to_string(), String::new(), 0)]);
    });
}

fn uncaught_exit(process: &mut Process, reason: AnyValue) -> Option<String> {
    let Stored { word, kind } = Stored::of(reason);
    process.exit_reason = None;
    process.exit_class = ExitClass::Normal;
    process.unwinding = false;
    fz_exit(process, word, kind);
    assert!(
        process.exit_reason.is_some(),
        "an exit nothing handles ends the process"
    );
    failure_line(process, RaiseKind::Exit, reason, true)
}

#[test]
fn an_uncaught_exit_prints_its_reason_and_exits_1_unless_the_reason_is_a_shutdown() {
    with_observed_process(|process, observed| {
        let reason = pair(process, atom(process, "bad"), atom(process, "reason"));
        assert_eq!(
            uncaught_exit(process, reason).as_deref(),
            Some("** (exit) {:bad, :reason}")
        );
        assert_eq!(process.exit_status(), 1);
        assert_eq!(observed.lines, ["** (exit) {:bad, :reason}"]);

        let reason = pair(process, atom(process, "other"), AnyValue::int(7));
        assert_eq!(uncaught_exit(process, reason).as_deref(), Some("** (exit) {:other, 7}"));
        assert_eq!(process.exit_status(), 1, "only a tuple led by :shutdown is a shutdown");
    });
}

#[test]
fn an_exit_with_a_shutdown_reason_ends_silently_with_the_status_elixirs_cli_gives() {
    let statuses = |process: &mut Process, reasons: Vec<AnyValue>| {
        reasons
            .into_iter()
            .map(|reason| {
                assert_eq!(uncaught_exit(process, reason), None, "a shutdown prints nothing");
                process.exit_status()
            })
            .collect::<Vec<_>>()
    };
    with_observed_process(|process, observed| {
        let shutdown = atom(process, "shutdown");
        let reasons = vec![
            atom(process, "normal"),
            shutdown,
            pair(process, shutdown, AnyValue::int(7)),
            pair(process, shutdown, AnyValue::int(0)),
            pair(process, shutdown, atom(process, "not_a_status")),
        ];
        assert_eq!(statuses(process, reasons), [0, 0, 7, 0, 0]);
        assert!(
            observed.lines.is_empty(),
            "no shutdown prints a line: {:?}",
            observed.lines
        );
        assert!(
            !process.ended_in_failure(),
            "the last of them left status 0, which is not a failure"
        );
    });
}

/// Runs `f` on a process whose fault sink records lines; answers the lines
/// and whether the process failed.
fn recording(f: impl FnOnce(&mut Process)) -> (Vec<String>, bool) {
    with_process(|process| {
        let mut lines: Vec<String> = Vec::new();
        let mut ctx = ExecCtx {
            scheduler: &mut lines as *mut Vec<String> as *mut (),
            fault: Some(recording_sink),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        f(process);
        process.ctx = std::ptr::null_mut();
        (lines, process.ended_in_failure())
    })
}

#[test]
fn a_raise_with_no_handler_prints_the_message_the_exception_carries() {
    let (lines, failed) = recording(|process| {
        declare(process, "Elixir.ArgumentError", &["message"]);
        let name = atom(process, "Elixir.ArgumentError");
        let message = binary(process, "argument error");
        raise_exception(process, name, &[("message", message)], None);
    });
    assert!(failed, "a raise fails the process through the panic route");
    assert_eq!(
        lines,
        ["** (ArgumentError) argument error"],
        "no module can be asked here, so the words the exception carries are printed"
    );
}

#[test]
fn a_raise_with_no_handler_and_no_message_prints_the_exception_as_a_value() {
    let (lines, failed) = recording(|process| {
        declare(process, "Elixir.MatchError", &["term"]);
        let name = atom(process, "Elixir.MatchError");
        raise_exception(process, name, &[("term", AnyValue::Int(7))], None);
    });
    assert!(failed);
    assert_eq!(
        lines,
        ["** (ErlangError) Erlang error: %MatchError{term: 7}"],
        "the words belong to the module, which the runtime does not ask"
    );
}

/// The fields of the exception a raise delivered to an interpreter handler.
fn delivered_exception(process: &mut Process, raise: impl FnOnce(&mut Process)) -> AnyValue {
    process.push_interpreter_handler();
    raise(process);
    let raised = process
        .raised
        .as_deref()
        .copied()
        .expect("the raise waits in the process");
    raised.value.value("exception")
}

#[test]
fn a_raised_exception_is_a_struct_of_its_module_holding_the_fields_it_was_given() {
    with_observed_process(|process, _| {
        declare(process, "Elixir.CaseClauseError", &["term"]);
        let name = atom(process, "Elixir.CaseClauseError");
        let exception = delivered_exception(process, |process| {
            raise_exception(process, name, &[("term", AnyValue::Int(3))], None);
        });
        let module = crate::module_name::ModuleName::from_atom_name("Elixir.CaseClauseError").expect("a module");
        let raised = exception.ref_word();
        assert!(
            process.heap.has_struct_layout_of(raised, &module),
            "the raised value is laid out as the struct its module declares"
        );
        assert_eq!(exception_name(process, exception), Some(name));
        assert_eq!(
            exception_field(process, exception, "term"),
            Some(AnyValue::Int(3)),
            "the subject is the exception's term, as in Elixir"
        );
        assert_eq!(
            exception_field(process, exception, "message"),
            None,
            "the message is computed by the module, not stored"
        );
    });
}

#[test]
#[should_panic(expected = "is raised before its struct is registered")]
fn an_exception_whose_struct_nothing_registered_cannot_be_raised() {
    with_observed_process(|process, _| {
        let name = atom(process, "Elixir.CaseClauseError");
        raise_exception(process, name, &[("term", AnyValue::Int(3))], None);
    });
}

#[test]
#[should_panic(expected = "is raised with no `term`")]
fn an_exception_is_raised_with_every_field_its_module_declares() {
    with_observed_process(|process, _| {
        declare(process, "Elixir.BadBooleanError", &["term", "operator"]);
        let name = atom(process, "Elixir.BadBooleanError");
        let or = atom(process, "or");
        raise_exception(process, name, &[("operator", or), ("left", AnyValue::Int(1))], None);
    });
}

fn undefined_function_raise(
    process: &mut Process,
    receiver: AnyValue,
    function: &str,
    arity: i64,
    module_is_defined: bool,
) -> (AnyValue, String) {
    declare_undefined_call_exceptions(process);
    process.push_interpreter_handler();
    let function = atom(process, function);
    raise_undefined_function(process, receiver, function, arity, module_is_defined);
    let raised = process.raised.take().expect("the raise waits in the process");
    let exception = raised.value.value("exception");
    let message = exception_field(process, exception, "message").expect("message");
    (exception, binary_text(message).expect("a binary message"))
}

#[test]
fn a_call_on_an_atom_that_reaches_no_function_raises_elixirs_undefined_function_error() {
    with_observed_process(|process, _| {
        let name = atom(process, "Elixir.UndefinedFunctionError");
        let square = atom(process, "Elixir.Square");
        let nowhere = atom(process, "nowhere");
        let nil = atom(process, "nil");

        let (exception, message) = undefined_function_raise(process, nowhere, "area", 1, false);
        assert_eq!(exception_name(process, exception), Some(name));
        assert_eq!(
            message, "function :nowhere.area/1 is undefined (module :nowhere is not available)",
            "an atom naming no module says the module is not available"
        );
        assert_eq!(exception_field(process, exception, "module"), Some(nowhere));
        assert_eq!(
            exception_field(process, exception, "function"),
            Some(atom(process, "area"))
        );
        assert_eq!(exception_field(process, exception, "arity"), Some(AnyValue::Int(1)));
        assert_eq!(exception_field(process, exception, "reason"), Some(nil));

        let (_, message) = undefined_function_raise(process, square, "nope", 0, true);
        assert_eq!(
            message, "function Square.nope/0 is undefined or private",
            "a module that lacks the function says so"
        );

        let (_, message) = undefined_function_raise(process, nil, "area", 1, false);
        assert_eq!(
            message, "function nil.area/1 is undefined",
            "nil is reported without a module"
        );
    });
}

#[test]
fn a_call_on_a_value_that_is_no_atom_raises_elixirs_argument_error() {
    with_observed_process(|process, _| {
        let name = atom(process, "Elixir.ArgumentError");

        let (exception, message) = undefined_function_raise(process, AnyValue::Int(1), "area", 1, false);
        assert_eq!(exception_name(process, exception), Some(name));
        assert_eq!(
            message,
            "you attempted to apply a function on 1. Modules (the first argument of apply) must always be an atom"
        );

        let (_, message) = undefined_function_raise(process, AnyValue::Int(1), "nope", 0, false);
        assert_eq!(
            message,
            "you attempted to apply a function named :nope on 1. If you are using Kernel.apply/3, make sure the \
             module is an atom. If you are using the dot syntax, such as module.function(), make sure the \
             left-hand side of the dot is an atom representing a module",
            "a call with no arguments names the function, as it may have been meant as a field read"
        );
    });
}

#[test]
fn the_extern_raise_finds_the_receiver_among_the_modules_that_lack_the_function() {
    with_observed_process(|process, _| {
        process.push_interpreter_handler();
        let square = atom(process, "Elixir.Square");
        let circle = atom(process, "Elixir.Circle");
        let nope = atom(process, "nope");
        let modules = [square, circle].into_iter().fold(AnyValue::EmptyList, |tail, module| {
            let cell = process.heap.alloc_list_cons_any(module, tail);
            AnyValue::from_ref(cell).expect("a list cell")
        });
        let Stored {
            word: receiver_word,
            kind: receiver_kind,
        } = Stored::of(square);
        let function = nope.ref_word().raw_word();
        let modules = modules.ref_word().raw_word();

        declare_undefined_call_exceptions(process);
        fz_raise_undefined_function(process, receiver_word, receiver_kind, function, 0, modules);

        let raised = process
            .raised
            .as_deref()
            .copied()
            .expect("the raise waits in the process");
        let exception = raised.value.value("exception");
        let message = exception_field(process, exception, "message").expect("message");
        assert_eq!(
            binary_text(message).as_deref(),
            Some("function Square.nope/0 is undefined or private")
        );
    });
}

/// A call on a number reaches the runtime as the number's word and kind, with
/// no box to name it, and raises the ArgumentError Elixir raises for a
/// module that is not an atom.
#[test]
fn the_extern_raise_names_a_number_receiver_by_its_word_and_kind() {
    with_observed_process(|process, _| {
        process.push_interpreter_handler();
        let name = atom(process, "Elixir.ArgumentError");
        let nope = atom(process, "nope");
        let function = nope.ref_word().raw_word();
        let modules = AnyValueRef::empty_list().raw_word();
        let Stored { word, kind } = Stored::of(AnyValue::Int(7));

        declare_undefined_call_exceptions(process);
        fz_raise_undefined_function(process, word, kind, function, 1, modules);

        let raised = process
            .raised
            .as_deref()
            .copied()
            .expect("the raise waits in the process");
        let exception = raised.value.value("exception");
        assert_eq!(exception_name(process, exception), Some(name));
    });
}

fn declare_erlang_error(process: &Process) {
    declare(process, "Elixir.ErlangError", &["original", "reason"]);
}

fn tuple_parts(process: &mut Process, value: AnyValue) -> Vec<AnyValue> {
    let AnyValue::HeapRef(tuple) = value else {
        panic!("a tuple, not {value:?}");
    };
    (0..fz_tuple_size(process, tuple.raw_word()))
        .map(|index| fz_tuple_elem(process, tuple.raw_word(), index).value("a tuple element"))
        .collect()
}

fn list_items(process: &mut Process, mut list: AnyValueRef) -> Vec<AnyValue> {
    let mut items = Vec::new();
    while !list.is_empty_list() {
        items.push(list_head_stored(list).expect("a head").value("a list head"));
        list = list_tail_stored(list).expect("a tail").heap_ref();
    }
    let _ = process;
    items
}

fn the_call_raise(process: &mut Process, callee: AnyValue, args: &[AnyValue]) -> (AnyValue, AnyValue) {
    declare_erlang_error(process);
    process.push_interpreter_handler();
    raise_bad_call(process, callee, args);
    let raised = process.raised.take().expect("the raise waits in the process");
    (raised.value.value("exception"), raised.reason.value("reason"))
}

/// A call through a value that is no function raises the Erlang reason
/// `{:badfun, value}` in an `ErlangError`, which holds it as `original` and
/// which `catch :error` sees as the reason itself.
#[test]
fn a_call_through_a_value_that_is_no_function_raises_badfun_holding_the_value() {
    with_observed_process(|process, _| {
        let name = atom(process, "Elixir.ErlangError");
        let badfun = atom(process, "badfun");
        for callee in [
            AnyValue::Int(12),
            atom(process, "bad"),
            AnyValue::Float(1.5f64.to_bits()),
        ] {
            let (exception, reason) = the_call_raise(process, callee, &[AnyValue::Int(1)]);
            assert_eq!(exception_name(process, exception), Some(name));
            let original = exception_field(process, exception, "original").expect("original");
            assert_eq!(
                original, reason,
                "the reason a catch sees is the one the exception holds"
            );
            assert_eq!(tuple_parts(process, reason), [badfun, callee]);
        }
    });
}

/// A call through a function that takes another number of arguments raises
/// `{:badarity, {function, args}}`, the arguments in the order they were given.
#[test]
fn a_call_through_a_function_of_another_arity_raises_badarity_holding_the_function_and_its_arguments() {
    with_observed_process(|process, _| {
        let badarity = atom(process, "badarity");
        let bits = process
            .heap
            .alloc_closure(crate::any_value::ClosureDenotationId::user(0), 1, 0, 0, 0, &[]);
        let function =
            AnyValue::from_ref(AnyValueRef::from_raw_word(bits).expect("a closure ref")).expect("a function");
        let args = [AnyValue::Int(1), atom(process, "x"), AnyValue::Float(2.5f64.to_bits())];

        let (_, reason) = the_call_raise(process, function, &args);

        let [tag, payload] = tuple_parts(process, reason)[..] else {
            panic!("a pair");
        };
        assert_eq!(tag, badarity);
        let [held, listed] = tuple_parts(process, payload)[..] else {
            panic!("a pair");
        };
        assert_eq!(held, function);
        let AnyValue::HeapRef(listed) = listed else {
            panic!("a list");
        };
        assert_eq!(list_items(process, listed), args);
    });
}

/// A function called with no arguments that takes one is a bad arity with an
/// empty list of them.
#[test]
fn a_function_called_with_no_arguments_raises_badarity_with_the_empty_list() {
    with_observed_process(|process, _| {
        let bits = process
            .heap
            .alloc_closure(crate::any_value::ClosureDenotationId::user(0), 1, 0, 0, 0, &[]);
        let function =
            AnyValue::from_ref(AnyValueRef::from_raw_word(bits).expect("a closure ref")).expect("a function");
        let (_, reason) = the_call_raise(process, function, &[]);
        let payload = tuple_parts(process, reason)[1];
        assert_eq!(tuple_parts(process, payload)[1], AnyValue::EmptyList);
    });
}

/// Compiled code hands the runtime the callee as a word and a kind, and the
/// arguments as an array of the same pairs, so no number is boxed to be named.
#[test]
fn the_extern_raise_reads_the_callee_and_the_arguments_as_words_and_kinds() {
    with_observed_process(|process, _| {
        declare_erlang_error(process);
        process.push_interpreter_handler();
        let badfun = atom(process, "badfun");
        let args = [Stored::of(AnyValue::Int(7)), Stored::of(atom(process, "y"))];
        let Stored { word, kind } = Stored::of(AnyValue::Int(12));

        fz_raise_bad_call(process, word, kind, args.as_ptr(), args.len() as u64);

        let raised = process.raised.take().expect("the raise waits in the process");
        let reason = raised.reason.value("reason");
        assert_eq!(tuple_parts(process, reason), [badfun, AnyValue::Int(12)]);
    });
}

extern "C" fn recording_halt(scheduler: *mut (), status: i32) {
    unsafe { &mut *(scheduler as *mut Vec<i32>) }.push(status);
}

#[test]
fn a_halt_reports_its_status_and_ends_the_process_past_every_handler_without_a_line() {
    with_process(|process| {
        let mut halts: Vec<i32> = Vec::new();
        let mut ctx = ExecCtx {
            scheduler: &mut halts as *mut Vec<i32> as *mut (),
            halt: Some(recording_halt),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        let handler = handler_template(process);
        push_compiled(process, handler);

        fz_system_halt(process, 3);

        assert_eq!(halts, [3], "the scheduler is told the program's status once");
        assert!(process.exit_reason.is_some(), "the process ends");
        assert_eq!(
            process.exit_class,
            ExitClass::Normal,
            "a halt is no failure of the process"
        );
        assert_eq!(
            process.handlers.depth(),
            1,
            "no handler is searched, so none is consumed"
        );
        assert!(process.raised.is_none() && !process.has_delivered_handler());
    });
}

/// Intent: the line Elixir's command line prints for a main process an exit
/// signal ended names the main process and words the reason as
/// `Exception.format_exit/1` does.
#[test]
fn a_main_process_ended_by_a_signal_is_worded_as_elixirs_command_line_words_it() {
    with_process(|process| {
        declare(process, "Elixir.RuntimeError", &["message"]);
        let raised = exception(process, "Elixir.RuntimeError", "boom");
        let error = process.heap.alloc_tuple(&[raised, AnyValue::EmptyList]);
        let nocatch = process
            .heap
            .alloc_tuple(&[atom(process, "nocatch"), atom(process, "t")]);
        let thrown = process.heap.alloc_tuple(&[nocatch, AnyValue::EmptyList]);
        let shutdown = process.heap.alloc_tuple(&[atom(process, "shutdown"), AnyValue::Int(3)]);
        let other = process.heap.alloc_tuple(&[atom(process, "badthing"), AnyValue::Int(1)]);
        let words = [
            (atom(process, "bye"), ":bye"),
            (atom(process, "normal"), "normal"),
            (atom(process, "shutdown"), "shutdown"),
            (atom(process, "killed"), "killed"),
            (shutdown, "shutdown: 3"),
            (other, "{:badthing, 1}"),
            (error, "an exception was raised:\n    ** (RuntimeError) boom"),
            (
                thrown,
                "an exception was raised:\n    ** (ErlangError) Erlang error: {:nocatch, :t}",
            ),
        ];
        for (reason, expected) in words {
            assert_eq!(
                signalled_main_line(process, reason),
                format!("** (EXIT from #PID<0.1.0>) {expected}")
            );
        }
    });
}

/// Intent: a main process an exit signal ends reports it once and fails the
/// program, whatever the reason: `:normal` and a shutdown are not clean endings
/// there, as they are when main exits itself.
#[test]
fn a_main_process_ended_by_a_signal_reports_it_and_fails_whatever_the_reason() {
    for reason in ["normal", "shutdown", "bye"] {
        let (lines, failed) = recording(|process| {
            let reason = Stored::of(atom(process, reason));
            process.apply_exit(process.pid, reason);
        });
        assert!(failed, "{reason}");
        assert_eq!(lines.len(), 1, "{reason}");
        assert!(
            lines[0].starts_with("** (EXIT from #PID<0.1.0>) "),
            "{reason}: {lines:?}"
        );
    }
}

/// What `unquote(value)` of an invalid `value` raises, as the line an uncaught
/// raise would print.
fn unquote_raised(process: &mut Process, value: AnyValue) -> String {
    let (_, exception) = delivered_by(process, value, |process, word, kind| {
        fz_unquote_raise(process, word, kind)
    });
    error_line(process, exception)
}

/// Intent: `unquote` of a value that is not quoted code raises an
/// `ArgumentError` worded as Elixir's, naming the value it was handed as a word
/// and kind: a map, an integer and a float each print as themselves.
#[test]
fn an_unquoted_invalid_value_raises_argument_error_naming_it_from_its_word_and_kind() {
    with_observed_process(|process, _| {
        declare_undefined_call_exceptions(process);
        let map = map(process, &[("a", AnyValue::int(1))]);
        let tail = "\nDid you forget to escape term using Macro.escape/1?";
        for (value, shown) in [
            (map, "%{a: 1}"),
            (AnyValue::int(41), "41"),
            (AnyValue::float(2.5), "2.5"),
        ] {
            let line = unquote_raised(process, value);
            assert_eq!(
                line,
                format!("** (ArgumentError) tried to unquote invalid AST: {shown}{tail}")
            );
        }
    });
}
