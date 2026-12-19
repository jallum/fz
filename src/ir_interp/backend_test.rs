use super::*;
use crate::compiler2::pull::TransportCarrier;
use crate::compiler2::transport::{LaneDescr, TransportClass};
use crate::compiler2::{
    AbiValueRepr, ActivationKey, BackendEntryOrigin, BackendSemanticInputLayout, BackendValueLayout, CallSiteId,
    ClosureCallEdge, ControlEntryId, ExecutableNeed, ModuleId, RootId, Ty, World,
};
use crate::source::Span;
use crate::telemetry::ConfiguredTelemetry;
use fz_runtime::counting::Counting;
use fz_runtime::ir_runtime::{fz_list_head, fz_list_tail};

/// Entry dispatch refuses to decide when an input its plan reads never
/// arrived: the questions it asks have no value to ask them of.
#[test]
fn entry_dispatch_refuses_an_input_its_plan_reads_but_never_received() {
    use crate::dispatch_matrix::pattern::{PatternRow, SourcePatternRows, pattern_dispatch_from_source};
    let plan = pattern_dispatch_from_source::<crate::compiler2::Ty>(SourcePatternRows::lexical(
        1,
        vec![
            PatternRow {
                patterns: vec![crate::ast::Spanned::dummy(crate::ast::Pattern::Int(1))],
                preconditions: Vec::new(),
                guard: None,
                body_id: 0,
            },
            PatternRow {
                patterns: vec![crate::ast::Spanned::dummy(crate::ast::Pattern::Wildcard)],
                preconditions: Vec::new(),
                guard: None,
                body_id: 1,
            },
        ],
    ))
    .expect("a two-clause head compiles");
    let dispatch = crate::compiler2::ExecutableDispatch::new(Rc::new(plan), vec![0, 1]);
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    runtime.current_proc = runtime.process_ptr(1).unwrap();
    let mut world = crate::compiler2::World::new();
    let program = empty_backend_program();
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let nothing = transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "head", 1);
    let ty = world.types_mut().any();
    let key = ExecutableKey {
        activation: crate::compiler2::ActivationKey::from_inputs(
            crate::compiler2::RootId::for_test(0),
            function,
            &[ty],
            world.types_mut(),
        ),
        need: crate::compiler2::ExecutableNeed::Value,
    };
    let executable = BackendExecutable::for_test(key, ty, nothing);
    let error = select_clause(
        &mut runtime,
        world.types(),
        &transport,
        &program,
        &Module::default(),
        &dispatch,
        &[None],
        &executable,
    )
    .expect_err("the plan reads the only input, which never arrived");
    assert_eq!(error, "backend clause dispatch required omitted semantic input 0");
}

#[test]
fn a_panicking_main_fails_the_run_without_terminating_the_interpreter_host() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission, RunFailure};
    use crate::exec::runtime::ProcessExitCapture;

    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let exits = ProcessExitCapture::new();
    exits.install(&tel);
    let dbg = crate::exec::runtime::DbgCapture::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(dbg.sink());
    compiler.submit_code(CodeSubmission {
        name: Some("composite_panic_reason.fz".into()),
        text: "def main() do\n  panic({:stop, [1, 2]})\n  dbg(:unreachable)\nend\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(
        compiler.run_root_interp(root),
        Err(RunFailure::MainFailed),
        "a panic fails the main process; the run reports that, not an interpreter error"
    );
    assert!(
        dbg.lines().is_empty(),
        "nothing after the panic runs: {:?}",
        dbg.lines()
    );
    assert_eq!(
        dbg.faults(),
        ["** (ErlangError) Erlang error: {:stop, [1, 2]}"],
        "the panic's value is the line the failed main ends with"
    );
    let main_exit = exits
        .by_pid(MAIN_PID)
        .expect("the failed main process still exits through the normal exit path");
    assert!(main_exit.failed, "the exit record says the process failed");

    let mut survivor = Compiler2::new(crate::telemetry::ConfiguredTelemetry::new());
    survivor.submit_code(CodeSubmission {
        name: Some("after_interpreted_panic.fz".into()),
        text: "def main(), do: 42\n".into(),
    });
    let survivor_root = survivor.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(survivor.run_root_interp(survivor_root), Ok(42));
}

#[test]
fn a_panic_during_macro_expansion_becomes_the_expansion_error() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};

    let dbg = crate::exec::runtime::DbgCapture::new();
    let mut compiler = Compiler2::new(crate::telemetry::ConfiguredTelemetry::new());
    compiler.set_output(dbg.sink());
    compiler.submit_code(CodeSubmission {
        name: Some("panic_callback_error.fz".into()),
        text: "def main(), do: panic(9)\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler
        .run_root_interp(root)
        .expect_err("compile and execute real Kernel panic path");
    assert_eq!(
        dbg.faults(),
        ["** (ErlangError) Erlang error: 9"],
        "the program run ends with the panic's line"
    );
    let program = compiler.retained_backend_program(root);
    let signature = program
        .executables()
        .iter()
        .find_map(|executable| match &executable.body {
            BackendBody::Extern { signature } if signature.symbol == "fz_panic" => Some(signature.clone()),
            _ => None,
        })
        .expect("real lowered fz_panic declaration");

    let names = program.atom_names.iter().cloned().collect::<Vec<_>>();
    let module = Module::default();
    let transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut runtime = IrInterpRuntime::fresh_with_atoms(names, Counting::MEMORY);
    let process = runtime.process_ptr(1).unwrap();
    runtime.current_proc = process;
    let types = compiler.world_mut().types_mut() as *mut crate::compiler2::Types;
    let mut scheduler_adapter = BackendSchedulerAdapter {
        runtime: &mut runtime,
        types,
        transport: &transport,
        tel: &tel,
        program: program.as_ref(),
        module: &module,
    };
    let mut exec_ctx = ExecCtx {
        scheduler: &mut scheduler_adapter as *mut BackendSchedulerAdapter<_> as *mut (),
        fault: Some(macro_fault_hook::<crate::telemetry::ConfiguredTelemetry>),
        ..ExecCtx::empty()
    };
    unsafe { &mut *process }.ctx = &mut exec_ctx;

    let error = call_lowered_extern(&mut runtime, &signature, None, &[AnyValue::Int(9)])
        .expect_err("a macro run's fault sink turns the failure line into the expansion's error");
    assert_eq!(error, "** (ErlangError) Erlang error: 9");
    assert_eq!(
        runtime.take_callback_error(),
        None,
        "the callback error is consumed once"
    );
}

#[test]
fn a_foreign_function_declared_never_cannot_return_into_interpreted_code() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};

    let mut compiler = Compiler2::new(crate::telemetry::ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("returning_never_extern.fz".into()),
        text: "extern \"C\" defp _test_never_returns() :: none\ndef main() do\n  _test_never_returns()\n  dbg(:unreachable)\nend\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    let error = compiler
        .run_root_interp(root)
        .expect_err("a Never extern returning is a runtime contract violation");
    let crate::compiler2::RunFailure::Error(error) = error else {
        panic!("a contract violation is an interpreter error, not a failed process: {error}");
    };
    assert!(
        error.contains("extern `_test_never_returns` declared Never returned"),
        "the generic return policy must diagnose the declaration, not resume unreachable source: {error}",
    );
}

#[test]
fn generic_spawn_dispatch_returns_adapter_error_before_pid_sentinel() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};

    let mut compiler = Compiler2::new(crate::telemetry::ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("spawn_callback_error.fz".into()),
        text: "def main(), do: spawn(fn () -> nil end)\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect("compile real Kernel spawn path");
    let program = compiler.retained_backend_program(root);
    let signature = program
        .executables()
        .iter()
        .find_map(|executable| match &executable.body {
            BackendBody::Extern { signature } if signature.symbol == "fz_spawn" => Some(signature.clone()),
            _ => None,
        })
        .expect("real lowered fz_spawn declaration");
    assert_eq!(signature.abi, crate::fz_ir::ExternAbi::Fz);
    assert_eq!(signature.params, [crate::fz_ir::ExternTy::Any]);
    assert_eq!(
        signature.ret,
        crate::fz_ir::ExternTy::Opaque(fz_runtime::any_value::ValueKind::PID)
    );

    let names = program.atom_names.iter().cloned().collect::<Vec<_>>();
    let module = Module::default();
    let transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut runtime = IrInterpRuntime::fresh_with_atoms(names, Counting::MEMORY);
    let sender = runtime.process_ptr(1).unwrap();
    runtime.current_proc = sender;
    let types = compiler.world_mut().types_mut() as *mut crate::compiler2::Types;
    let mut scheduler_adapter = BackendSchedulerAdapter {
        runtime: &mut runtime,
        types,
        transport: &transport,
        tel: &tel,
        program: program.as_ref(),
        module: &module,
    };
    let mut exec_ctx = ExecCtx {
        scheduler: &mut scheduler_adapter as *mut BackendSchedulerAdapter<_> as *mut (),
        spawn: Some(interp_spawn_hook::<crate::telemetry::ConfiguredTelemetry>),
        ..ExecCtx::empty()
    };
    unsafe { &mut *sender }.ctx = &mut exec_ctx;

    let result = call_lowered_extern(&mut runtime, &signature, None, &[AnyValue::Atom(9)]);
    let error = result.expect_err("a non-closure must not become pid sentinel 0");
    assert!(
        error.contains("call_closure on non-closure value"),
        "the scheduler adapter's actual closure error must cross the physical extern call: {error}",
    );
    assert_eq!(
        runtime.take_callback_error(),
        None,
        "generic return handling consumes the callback error exactly once",
    );
}

#[test]
fn scheduler_adapter_copies_spawn_inputs_and_dead_send_is_observation_free() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};

    let mut compiler = Compiler2::new(crate::telemetry::ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("scheduler_adapter_ownership.fz".into()),
        text: "def main(), do: nil\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect("compile ownership witness");
    let program = compiler.retained_backend_program(root);
    let executable = backend_executable_ref(&program, compiler.world().types(), program.entry()).unwrap();
    let names = program.atom_names.iter().cloned().collect::<Vec<_>>();
    let module = Module::default();
    let mut runtime = IrInterpRuntime::fresh_with_atoms(names, Counting::MEMORY);
    let sender = runtime.process_ptr(1).unwrap();
    runtime.current_proc = sender;
    let input = interp_list_cons(sender, AnyValue::Int(1), AnyValue::EmptyList, "spawn input").unwrap();
    let input_ref = input.as_any_value_ref(sender).unwrap();

    let receiver_pid = runtime
        .spawn_backend(sender, Rc::clone(&executable), smallvec::smallvec![input])
        .unwrap();
    let BackendResumeEntry::Executable { args, .. } =
        runtime.backend_resume.get(&receiver_pid).expect("spawned child entry")
    else {
        panic!("spawned child starts at its executable")
    };
    let copied = args[0]
        .as_any_value_ref(runtime.process_ptr(receiver_pid).unwrap())
        .unwrap();
    let input_addr = input_ref.heap_addr(ValueKind::LIST).unwrap();
    let copied_addr = copied.heap_addr(ValueKind::LIST).unwrap();
    assert_ne!(copied_addr, input_addr);
    assert!(unsafe { &*sender }.heap.contains_heap_addr(input_addr));
    assert!(
        runtime
            .process_ref(receiver_pid)
            .unwrap()
            .heap
            .contains_heap_addr(copied_addr)
    );

    runtime.backend_resume.remove(&receiver_pid);
    runtime.tasks.retire(receiver_pid);
    let message = interp_list_cons(sender, AnyValue::Int(2), AnyValue::EmptyList, "send message").unwrap();
    let message_ref = Stored::of(message.value(sender).unwrap());
    let before_heap = unsafe { &*sender }.node.alloc_stats();
    let before_queue = runtime.core.queued().clone();
    let before_resume_len = runtime.backend_resume.len();
    let before_parked_len = runtime.backend_parked.len();

    for pid in [receiver_pid, u32::MAX] {
        runtime
            .send_ref(
                compiler.world_mut().types_mut(),
                &TransportStore::new(&mut crate::compiler2::Types::new()),
                &crate::telemetry::ConfiguredTelemetry::new(),
                &program,
                &module,
                &pid,
                message_ref,
            )
            .unwrap();
    }

    assert!(runtime.process_ref(receiver_pid).is_none(), "an exited process is gone");
    assert_eq!(unsafe { &*sender }.node.alloc_stats(), before_heap);
    assert_eq!(runtime.core.queued(), &before_queue);
    assert_eq!(runtime.backend_resume.len(), before_resume_len);
    assert_eq!(runtime.backend_parked.len(), before_parked_len);
}

#[test]
fn parked_receive_copies_only_winning_subjects_into_receiver_heap() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
    let mut compiler = Compiler2::new(crate::telemetry::ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("parked_projection.fz".into()),
        text: "def main() do\n receive do\n [_, h | t] -> [h | t]\n end\nend\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect("compile and park receive");
    let program = compiler.retained_backend_program(root);
    let executable = backend_executable_ref(&program, compiler.world().types(), program.entry()).unwrap();
    let entries = entries_for_executable(&executable).unwrap();
    let owner = entries
        .iter()
        .position(|entry| matches!(entry.tail, BackendTail::Receive(_)))
        .unwrap();
    let source = entries
        .iter()
        .flat_map(|entry| &entry.steps)
        .find_map(|step| match step {
            ProgramStep::List {
                retention: Some(retention),
                ..
            } => Some(retention.source),
            _ => None,
        })
        .expect("physical exact source operand");
    let names = program.atom_names.iter().cloned().collect::<Vec<_>>();
    let module = Module::default();
    let mut runtime = IrInterpRuntime::fresh_with_atoms(names, Counting::MEMORY);
    let sender = runtime.process_ptr(1).unwrap();
    runtime.current_proc = sender;
    let receiver_pid = runtime
        .spawn_backend(sender, Rc::clone(&executable), Lanes::new())
        .unwrap();
    runtime.backend_parked.insert(
        receiver_pid,
        BackendParkRecord {
            executable,
            entry: crate::compiler2::ControlEntryId::from_u32(owner as u32),
            env: Frame::sized(crate::compiler2::BackendExecutable::TEST_VALUE_COUNT),
            continuations: Vec::new(),
            after_timer: None,
        },
    );
    let mut ignored = AnyValue::EmptyList;
    for value in 0..20 {
        ignored = interp_list_cons(sender, AnyValue::Int(value), ignored, "ignored").unwrap();
    }
    let tail = interp_list_cons(sender, AnyValue::Int(2), AnyValue::EmptyList, "tail").unwrap();
    let retained = interp_list_cons(sender, AnyValue::Int(1), tail, "source").unwrap();
    let message = interp_list_cons(sender, ignored, retained, "message").unwrap();
    let sender_cons_before = unsafe { &*sender }.node.alloc_stats().list_cons.allocs;
    let (types, transport, _) = compiler.world_mut().types_transport_and_output();
    runtime
        .send_ref(
            types,
            transport,
            &crate::telemetry::ConfiguredTelemetry::new(),
            &program,
            &module,
            &receiver_pid,
            Stored::of(message.value(sender).unwrap()),
        )
        .unwrap();
    runtime
        .deliver_in_queue(
            transport,
            &crate::telemetry::ConfiguredTelemetry::new(),
            &program,
            &module,
            receiver_pid,
        )
        .unwrap();
    let BackendResumeEntry::Entry { env, .. } = runtime.take_backend_resume(receiver_pid).expect("winning wake") else {
        panic!("direct outcome entry")
    };
    let receiver = runtime.process_ptr(receiver_pid).unwrap();
    let copied = env_get(
        &TransportStore::new(&mut crate::compiler2::Types::new()),
        receiver,
        &env,
        source,
    )
    .unwrap()
    .as_any_value_ref(receiver)
    .unwrap();
    let address = copied.heap_addr(ValueKind::LIST).expect("retained cell");
    assert!(unsafe { &*receiver }.heap.contains_heap_addr(address));
    assert!(!unsafe { &*sender }.heap.contains_heap_addr(address));
    assert_eq!(
        unsafe { &*sender }.node.alloc_stats().list_cons.allocs - sender_cons_before,
        2,
        "the delivery places only the sender's copy of the two-cell winning source; the ignored list and outer \
         cell stay behind and the receiver places nothing"
    );
    let mut roots = [copied];
    drop(unsafe { &mut *receiver }.heap.collect(&mut roots));
    let source = roots[0].raw_word();
    let head = fz_list_head(source);
    let tail = fz_list_tail(source);
    let retained = fz_runtime::ir_runtime::fz_list_reuse_or_cons_parts(
        receiver, source, head.word, head.kind, tail.word, tail.kind, 0,
    );
    assert_eq!(retained, source, "receiver GC preserves the exact retention operand");
}

#[test]
fn generic_callable_input_retains_structure_without_demanding_a_box() {
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let callable = transport
        .interners_mut()
        .intern_callable(crate::compiler2::transport::CallableDescr {
            function: None,
            arity: 0,
            capture_layouts: Box::default(),
        });
    let shape = transport.interners_mut().intern_shape(ShapeDescr::Callable(callable));
    let value = decode_transport_layout(&transport, &[], TransportLayout::structural(shape), &mut 0)
        .expect("an unused structural callable input requires no runtime allocation");
    assert!(
        matches!(value, BackendBoundValue::Transport { shape: actual, lanes } if actual == shape && lanes.is_empty())
    );
}

#[test]
fn zero_lane_inputs_preserve_tuple_structure_without_inventing_absence() {
    let mut world = crate::compiler2::World::new();
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let nothing = transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "zero_lane", 4);
    let zero_capture = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "zero_capture", 0);
    let callable = transport
        .interners_mut()
        .intern_callable(crate::compiler2::transport::CallableDescr {
            function: Some(zero_capture),
            arity: 0,
            capture_layouts: Box::default(),
        });
    let callable = transport.interners_mut().intern_shape(ShapeDescr::Callable(callable));
    let empty_tuple = tuple_shape(&mut transport, &[]);
    let tuple = tuple_shape(&mut transport, &[empty_tuple, callable]);
    let ty = world.types_mut().any();
    let key = ExecutableKey {
        activation: crate::compiler2::ActivationKey::from_inputs(
            crate::compiler2::RootId::for_test(0),
            function,
            &[ty; 4],
            world.types_mut(),
        ),
        need: crate::compiler2::ExecutableNeed::Value,
    };
    let mut executable = BackendExecutable::for_test(key, ty, nothing);
    let empty_layout = executable.abi.return_layout.layout.clone();
    Rc::make_mut(&mut executable.abi).semantic_inputs = [nothing, callable, tuple]
        .into_iter()
        .enumerate()
        .map(|(semantic_index, structural)| {
            let mut layout = empty_layout.clone();
            layout.structural = structural;
            crate::compiler2::BackendSemanticInputLayout { semantic_index, layout }
        })
        .collect();
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    let bound =
        bind_executable_inputs(&transport, world.types(), &mut runtime, &executable, &[]).expect("zero physical lanes");
    assert!(
        matches!(&bound[0], Some(BackendBoundValue::Absent)),
        "a published Nothing layout carries explicit absence"
    );
    assert!(
        matches!(&bound[1], Some(BackendBoundValue::Transport { shape, lanes }) if *shape == callable && lanes.is_empty()),
        "a published lane-free callable retains its structural identity"
    );
    assert!(
        matches!(&bound[2], Some(BackendBoundValue::Transport { shape, lanes }) if *shape == tuple && lanes.is_empty()),
        "a recursive zero-lane tuple is a concrete structural value"
    );
    assert!(
        bound[3].is_none(),
        "only an unpublished semantic ordinal remains missing"
    );
    for (index, input) in executable.abi.semantic_inputs.iter().enumerate() {
        assert!(input.layout.publishes_no_lanes());
        assert_eq!(
            transport
                .interners()
                .shape(input.layout.structural)
                .is_semantically_absent(),
            index == 0
        );
        let layout = input.layout.clone();
        let result = bind_delivered_value(
            &transport,
            &empty_backend_program(),
            std::ptr::null_mut(),
            crate::compiler2::ControlEntryId::from_u32(0),
            None,
            &layout,
        );
        assert_eq!(
            result.is_ok(),
            index == 0,
            "only Nothing/Absent permits a missing delivery"
        );
        let mut lane_index = 0;
        let decoded = decode_transport_layout(
            &transport,
            &[],
            TransportLayout::structural(input.layout.structural),
            &mut lane_index,
        )
        .unwrap();
        assert_eq!(
            matches!(decoded, BackendBoundValue::Absent),
            index == 0,
            "zero lanes do not imply semantic absence"
        );
        assert_eq!(
            encode_for_layout(
                &transport,
                std::ptr::null_mut(),
                &BackendBoundValue::Absent,
                input.layout.structural
            )
            .is_ok(),
            index == 0,
            "an absent value cannot satisfy a zero-lane tuple or callable contract"
        );
    }
    runtime.current_proc = runtime.process_ptr(1).unwrap();
    for structural in [callable, tuple, empty_tuple] {
        Rc::make_mut(&mut executable.abi).return_layout.layout.structural = structural;
        let entries = [BackendEntry {
            span: crate::source::Span::DUMMY,
            origin: crate::compiler2::BackendEntryOrigin::Branch,
            params: Vec::new(),
            captures: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: Vec::new(),
            tail: BackendTail::Value {
                value: ValueId::from_u32(99),
                dest: ControlDestination::Return,
            },
        }];
        let result = step_eval_entry(
            &mut runtime,
            world.types_mut(),
            &transport,
            &crate::telemetry::ConfiguredTelemetry::new(),
            &empty_backend_program(),
            &Module::default(),
            &Rc::new(executable.clone()),
            &entries,
            crate::compiler2::ControlEntryId::from_u32(0),
            Frame::sized(crate::compiler2::BackendExecutable::TEST_VALUE_COUNT),
            Vec::new(),
        );
        if structural == empty_tuple {
            assert!(
                matches!(result, Ok(BackendEvalTransition::Done(_))),
                "a zero-lane tuple return decodes its concrete contract without reading the missing value"
            );
        } else {
            let refusal = result
                .err()
                .expect("a callable no construction built has no value to return, alone or inside a tuple");
            assert!(
                format!("{refusal:?}").contains("direct-only callable"),
                "the refusal names the state: {refusal:?}"
            );
        }
    }
}

#[test]
fn entry_dispatch_does_not_materialize_unneeded_structural_inputs() {
    use crate::dispatch_matrix::demand::DispatchDemand;
    use crate::dispatch_matrix::pattern::{PatternRow, SourcePatternRows, pattern_dispatch_from_source};
    let mut world = crate::compiler2::World::new();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "ignore_tuple", 1);
    let ty = world.types_mut().any();
    let key = ExecutableKey {
        activation: crate::compiler2::ActivationKey::from_inputs(
            crate::compiler2::RootId::for_test(0),
            function,
            &[ty],
            world.types_mut(),
        ),
        need: crate::compiler2::ExecutableNeed::Value,
    };
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let nothing = transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let tuple = tuple_shape(&mut transport, &[nothing]);
    let mut executable = BackendExecutable::for_test(key, ty, nothing);
    let abi = Rc::make_mut(&mut executable.abi);
    let mut layout = abi.return_layout.layout.clone();
    layout.structural = tuple;
    abi.semantic_inputs = Box::new([crate::compiler2::BackendSemanticInputLayout {
        semantic_index: 0,
        layout,
    }]);
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![PatternRow {
            patterns: vec![crate::ast::Spanned::dummy(crate::ast::Pattern::Wildcard)],
            preconditions: Vec::new(),
            guard: None,
            body_id: 0,
        }],
    ))
    .unwrap();
    let dispatch = ExecutableDispatch::new(Rc::new(plan), vec![0]);
    assert_eq!(
        dispatch.plan().input_demand(),
        [DispatchDemand::Ignore],
        "a wildcard head asks nothing of its parameter"
    );
    Rc::make_mut(&mut abi.materialized).entry_dispatch = Some(dispatch);
    let value = ValueId::from_u32(0);
    let result_value = ValueId::from_u32(1);
    executable.body = BackendBody::Clauses {
        clauses: vec![crate::compiler2::BackendClause {
            span: crate::source::Span::DUMMY,
            params: vec![value],
            arguments: Box::default(),
            entry: crate::compiler2::ControlEntryId::from_u32(0),
        }],
        entries: vec![BackendEntry {
            span: crate::source::Span::DUMMY,
            origin: crate::compiler2::BackendEntryOrigin::Clause,
            params: Vec::new(),
            captures: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: vec![ProgramStep::Const {
                value: result_value,
                literal: crate::ground_value::GroundValue::Int(42).into(),
            }],
            tail: BackendTail::Value {
                value: result_value,
                dest: ControlDestination::Return,
            },
        }],
        generated: Vec::new(),
    };
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    runtime.current_proc = runtime.process_ptr(1).unwrap();
    let result = step_backend_executable(
        &mut runtime,
        world.types_mut(),
        &transport,
        &crate::telemetry::ConfiguredTelemetry::new(),
        &empty_backend_program(),
        &Module::default(),
        Rc::new(executable),
        Lanes::new(),
        Vec::new(),
    );
    let result = result.unwrap_or_else(|error| panic!("entry dispatch must reach its body: {error}"));
    assert!(
        matches!(result, BackendEvalTransition::Done(value) if value.as_i64() == Some(42)),
        "dispatch must preserve the partial tuple for its body without trying to box its absent field"
    );
}

/// A lane-form tuple parameter is decided from its lanes.
///
/// The input arrives as a two-field tuple whose first field carries nothing
/// and whose second is one lane. The clause head asks about both: the arity,
/// and the literal in field 1. Neither question needs a heap tuple, and one
/// could not be built anyway, because the absent field has no value.
#[test]
fn entry_dispatch_decides_a_lane_form_tuple_from_its_lanes() {
    use crate::dispatch_matrix::demand::DispatchDemand;
    use crate::dispatch_matrix::pattern::{PatternRow, SourcePatternRows, pattern_dispatch_from_source};
    use std::collections::BTreeMap;
    let mut world = crate::compiler2::World::new();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "unwrap_tuple", 1);
    let ty = world.types_mut().any();
    let key = ExecutableKey {
        activation: crate::compiler2::ActivationKey::from_inputs(
            crate::compiler2::RootId::for_test(0),
            function,
            &[ty],
            world.types_mut(),
        ),
        need: crate::compiler2::ExecutableNeed::Value,
    };
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let int = world.types_mut().int();
    let lane = transport
        .interners_mut()
        .intern_lane(crate::compiler2::transport::LaneDescr {
            ty: int,
            class: crate::compiler2::transport::TransportClass::Value,
        });
    let nothing = transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let scalar = transport.interners_mut().intern_shape(ShapeDescr::Lane(lane));
    let tuple = tuple_shape(&mut transport, &[nothing, scalar]);
    let mut executable = BackendExecutable::for_test(key, ty, nothing);
    let abi = Rc::make_mut(&mut executable.abi);
    let mut layout = abi.return_layout.layout.clone();
    layout.structural = tuple;
    abi.semantic_inputs = Box::new([crate::compiler2::BackendSemanticInputLayout {
        semantic_index: 0,
        layout,
    }]);
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![PatternRow {
            patterns: vec![crate::ast::Spanned::dummy(crate::ast::Pattern::Tuple(vec![
                crate::ast::Spanned::dummy(crate::ast::Pattern::Wildcard),
                crate::ast::Spanned::dummy(crate::ast::Pattern::Int(7)),
            ]))],
            preconditions: Vec::new(),
            guard: None,
            body_id: 0,
        }],
    ))
    .unwrap();
    // The plan the analysis hands an activation whose parameter is known to be
    // a pair: the arity question is already answered.
    let plan = plan
        .trimmed(
            &|id| match plan.graph.node(id) {
                Some(crate::dispatch_matrix::DispatchNode::Test { predicate, .. })
                    if matches!(predicate.region, crate::dispatch_matrix::Region::TupleArity(_)) =>
                {
                    crate::dispatch_matrix::LiveEdges::Match
                }
                _ => crate::dispatch_matrix::LiveEdges::Both,
            },
            &|_| false,
            &|_| false,
        )
        .expect("the arity question is settled by the parameter's shape");
    let dispatch = ExecutableDispatch::new(Rc::new(plan), vec![0]);
    assert_eq!(
        dispatch.plan().input_demand(),
        [DispatchDemand::TupleFields(BTreeMap::from([(
            1,
            DispatchDemand::Class
        )]))],
        "the clause head questions its tuple parameter; the field is only type-tested"
    );
    Rc::make_mut(&mut abi.materialized).entry_dispatch = Some(dispatch);
    let value = ValueId::from_u32(0);
    let result_value = ValueId::from_u32(1);
    executable.body = BackendBody::Clauses {
        clauses: vec![crate::compiler2::BackendClause {
            span: crate::source::Span::DUMMY,
            params: vec![value],
            arguments: Box::default(),
            entry: crate::compiler2::ControlEntryId::from_u32(0),
        }],
        entries: vec![BackendEntry {
            span: crate::source::Span::DUMMY,
            origin: crate::compiler2::BackendEntryOrigin::Clause,
            params: Vec::new(),
            captures: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: vec![ProgramStep::Const {
                value: result_value,
                literal: crate::ground_value::GroundValue::Int(42).into(),
            }],
            tail: BackendTail::Value {
                value: result_value,
                dest: ControlDestination::Return,
            },
        }],
        generated: Vec::new(),
    };
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    runtime.current_proc = runtime.process_ptr(1).unwrap();
    let result = step_backend_executable(
        &mut runtime,
        world.types_mut(),
        &transport,
        &crate::telemetry::ConfiguredTelemetry::new(),
        &empty_backend_program(),
        &Module::default(),
        Rc::new(executable),
        smallvec::smallvec![AnyValue::Int(7)],
        Vec::new(),
    );
    let result = result.unwrap_or_else(|error| panic!("entry dispatch must reach its body: {error}"));
    assert!(
        matches!(result, BackendEvalTransition::Done(value) if value.as_i64() == Some(42)),
        "the clause head decides the lane-form tuple without boxing it"
    );
}

#[test]
fn continuations_and_local_resumes_execute_the_retained_body_without_inventory_lookup() {
    let mut world = crate::compiler2::World::new();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "retained_resume", 0);
    let key = ExecutableKey {
        activation: crate::compiler2::ActivationKey::from_inputs(
            crate::compiler2::RootId::for_test(0),
            function,
            &[],
            world.types_mut(),
        ),
        need: crate::compiler2::ExecutableNeed::Value,
    };
    let nothing = world.intern_shape(ShapeDescr::Nothing);
    let return_ty = world.types_mut().int();
    let mut executable = BackendExecutable::for_test(key.clone(), return_ty, nothing);
    let value = ValueId::from_u32(0);
    let first = crate::compiler2::ControlEntryId::from_u32(0);
    let last = crate::compiler2::ControlEntryId::from_u32(1);
    executable.body = BackendBody::Clauses {
        clauses: Vec::new(),
        entries: [ControlDestination::Deliver(last), ControlDestination::Return]
            .into_iter()
            .map(|dest| BackendEntry {
                span: crate::source::Span::DUMMY,
                origin: crate::compiler2::BackendEntryOrigin::Branch,
                params: Vec::new(),
                captures: Vec::new(),
                physical_captures: Vec::new(),
                physical_params: Vec::new(),
                steps: vec![ProgramStep::Const {
                    value,
                    literal: crate::ground_value::GroundValue::Int(42).into(),
                }],
                tail: BackendTail::Value { value, dest },
            })
            .collect(),
        generated: Vec::new(),
    };
    let executable = Rc::new(executable);
    let mut program = BackendProgram::empty(key.clone());
    program.add_executable(Rc::clone(&executable), world.types());
    let retained = backend_executable_ref(&program, world.types(), &key).expect("root boundary lookup");
    assert!(Rc::ptr_eq(&retained, &executable));
    let continuation = BackendContinuation {
        executable: retained,
        entry: first,
        parked: Parked::Resume(Frame::sized(crate::compiler2::BackendExecutable::TEST_VALUE_COUNT)),
    };
    program.remove_executable(&key, world.types());
    assert!(
        program.executables().is_empty(),
        "no ordinal or key lookup can find the retained frame"
    );

    let transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    runtime.current_proc = runtime.process_ptr(1).expect("test process");
    let next = continue_backend_value(
        &mut runtime,
        &transport,
        &program,
        BackendBoundValue::Runtime(AnyValue::Int(0)),
        vec![continuation],
    )
    .expect("retained continuation");
    let BackendEvalTransition::Next(BackendEvalState::Entry {
        executable: resumed,
        entry,
        env,
        continuations,
    }) = next
    else {
        panic!("continuation must resume its local body")
    };
    assert!(Rc::ptr_eq(&resumed, &executable));
    runtime
        .enqueue_backend_local_entry(1, resumed, entry, env, continuations)
        .expect("queue retained resume");
    let resume = runtime.take_backend_resume(1).expect("queued resume");
    let outcome = run_backend_resume(
        &mut runtime,
        world.types_mut(),
        &transport,
        &crate::telemetry::ConfiguredTelemetry::new(),
        &program,
        &Module::default(),
        resume,
    )
    .expect("local transitions must execute the retained allocation even without root membership");
    assert!(matches!(outcome, BackendRunStep::Done(value) if value.as_i64() == Some(42)));
}

fn empty_backend_program() -> BackendProgram {
    BackendProgram::empty_for_test()
}

fn encode_for_layout(
    transport: &TransportStore,
    process: *mut Process,
    value: &BackendBoundValue,
    shape: ShapeId,
) -> Result<Vec<AnyValue>, String> {
    encode_with_layout(transport, process, value, TransportLayout::structural(shape))
}

fn encode_with_layout(
    transport: &TransportStore,
    process: *mut Process,
    value: &BackendBoundValue,
    layout: TransportLayout,
) -> Result<Vec<AnyValue>, String> {
    let mut encoded = Lanes::new();
    encode_transport_layout(
        transport,
        &empty_backend_program(),
        process,
        value,
        layout,
        &mut encoded,
    )?;
    Ok(encoded.into_vec())
}

fn tuple_shape(transport: &mut TransportStore, fields: &[ShapeId]) -> ShapeId {
    transport.interners_mut().intern_shape(ShapeDescr::Tuple(
        fields
            .iter()
            .copied()
            .map(TransportLayout::structural)
            .collect::<Vec<_>>()
            .into_boxed_slice(),
    ))
}

#[test]
fn tuple_decode_keeps_an_absent_parent_decomposed_and_a_carried_parent_boxed() {
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let mut types = crate::compiler2::Types::new();
    let int = types.int();
    let tuple_ty = types.tuple(&[int]);
    let lane = transport
        .interners_mut()
        .intern_lane(crate::compiler2::transport::LaneDescr {
            ty: int,
            class: crate::compiler2::transport::TransportClass::Value,
        });
    let tuple_lane = transport
        .interners_mut()
        .intern_lane(crate::compiler2::transport::LaneDescr {
            ty: tuple_ty,
            class: crate::compiler2::transport::TransportClass::Value,
        });
    let scalar = transport.interners_mut().intern_shape(ShapeDescr::Lane(lane));
    let tuple = transport
        .interners_mut()
        .intern_shape(ShapeDescr::Tuple(Box::new([TransportLayout {
            structural: scalar,
            carrier: TransportCarrier::ValueRef(lane),
        }])));
    let args = [AnyValue::Int(7)];
    let mut decomposed_index = 0;
    let decomposed = decode_transport_layout(
        &transport,
        &args,
        TransportLayout::structural(tuple),
        &mut decomposed_index,
    )
    .expect("an absent parent carrier preserves its recursive physical lanes");
    assert!(matches!(
        decomposed,
        BackendBoundValue::Transport { shape, lanes }
            if shape == tuple && matches!(lanes.as_slice(), [AnyValue::Int(7)])
    ));
    assert_eq!(decomposed_index, 1);

    let mut boxed_index = 0;
    let boxed = decode_transport_layout(
        &transport,
        &args,
        TransportLayout {
            structural: tuple,
            carrier: TransportCarrier::ValueRef(tuple_lane),
        },
        &mut boxed_index,
    )
    .expect("the parent carrier dominates its structural tuple");
    assert!(matches!(boxed, BackendBoundValue::Runtime(AnyValue::Int(7))));
    assert_eq!(boxed_index, 1);
}

#[test]
fn tuple_encoding_reprojects_same_arity_partial_transport_by_position() {
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let nothing = transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let mut types = crate::compiler2::Types::new();
    let int = types.int();
    let inner_tuple_ty = types.tuple(&[int, int, int]);
    let outer_tuple_ty = types.tuple(&[int, inner_tuple_ty]);
    let lane = transport
        .interners_mut()
        .intern_lane(crate::compiler2::transport::LaneDescr {
            ty: int,
            class: crate::compiler2::transport::TransportClass::Value,
        });
    let scalar = transport.interners_mut().intern_shape(ShapeDescr::Lane(lane));
    let inner_tuple_lane = transport
        .interners_mut()
        .intern_lane(crate::compiler2::transport::LaneDescr {
            ty: inner_tuple_ty,
            class: crate::compiler2::transport::TransportClass::Value,
        });
    let inner_tuple_value = transport
        .interners_mut()
        .intern_shape(ShapeDescr::Lane(inner_tuple_lane));
    let outer_tuple_lane = transport
        .interners_mut()
        .intern_lane(crate::compiler2::transport::LaneDescr {
            ty: outer_tuple_ty,
            class: crate::compiler2::transport::TransportClass::Value,
        });
    let source_inner = tuple_shape(&mut transport, &[scalar, scalar, scalar]);
    let source = tuple_shape(&mut transport, &[nothing, source_inner]);
    let destination = tuple_shape(&mut transport, &[nothing, inner_tuple_value]);
    let selective_inner = tuple_shape(&mut transport, &[nothing, scalar, nothing]);
    let selective_destination = tuple_shape(&mut transport, &[nothing, selective_inner]);
    let required_absent_destination = tuple_shape(&mut transport, &[scalar, nothing]);
    let arity_mismatch_destination = tuple_shape(&mut transport, &[scalar]);
    let value = BackendBoundValue::Transport {
        shape: source,
        lanes: vec![AnyValue::Int(1), AnyValue::Int(2), AnyValue::Int(3)],
    };
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    let mut process = runtime.take_process(1).expect("test process");
    let process = &mut process as *mut Process;
    let encoded = encode_for_layout(&transport, process, &value, destination)
        .expect("the destination erases the absent field before encoding the required inner tuple");

    assert_eq!(encoded.len(), 1);
    assert!(
        matches!(encoded[0], AnyValue::Ref(_)),
        "the inner tuple crosses as one value ref"
    );
    assert_eq!(transport.interners().lane(inner_tuple_lane).ty, inner_tuple_ty);
    let inner_fields = (0..3)
        .map(|index| {
            interp_struct_field(process, encoded[0], index, "reprojected inner tuple field").and_then(|value| {
                value
                    .as_i64()
                    .ok_or_else(|| "inner tuple field was not an int".to_string())
            })
        })
        .collect::<Result<Vec<_>, _>>()
        .expect("the destination lane should hold the materialized inner tuple");
    assert_eq!(inner_fields, [1, 2, 3]);

    let selectively_encoded = encode_for_layout(&transport, process, &value, selective_destination)
        .expect("a second consumer should independently select one nested source field");
    assert_eq!(selectively_encoded.len(), 1);
    assert_eq!(selectively_encoded[0].as_i64(), Some(2));

    let source_with_present_discard = tuple_shape(&mut transport, &[scalar, source_inner]);
    let value_with_present_discard = BackendBoundValue::Transport {
        shape: source_with_present_discard,
        lanes: vec![AnyValue::Int(99), AnyValue::Int(1), AnyValue::Int(2), AnyValue::Int(3)],
    };
    let present_discarded = encode_for_layout(&transport, process, &value_with_present_discard, destination)
        .expect("destination Nothing should discard a present source field");
    assert_eq!(present_discarded.len(), 1);
    assert!(matches!(present_discarded[0], AnyValue::Ref(_)));

    let whole_carrier = encode_with_layout(
        &transport,
        process,
        &value_with_present_discard,
        TransportLayout {
            structural: source_with_present_discard,
            carrier: TransportCarrier::ValueRef(outer_tuple_lane),
        },
    )
    .expect("a whole tuple should satisfy an outer ValueRef carrier");
    assert_eq!(whole_carrier.len(), 1);
    assert!(matches!(whole_carrier[0], AnyValue::Ref(_)));
    assert!(
        encode_with_layout(
            &transport,
            process,
            &value,
            TransportLayout {
                structural: destination,
                carrier: TransportCarrier::ValueRef(outer_tuple_lane),
            },
        )
        .is_err(),
        "same-arity reprojection must not bypass an outer ValueRef obligation",
    );

    let required_absent = encode_for_layout(&transport, process, &value, required_absent_destination)
        .expect_err("a required destination field cannot be invented from an absent source field");
    assert_eq!(required_absent, "backend value was absent and cannot be materialized");

    let arity_mismatch = encode_for_layout(&transport, process, &value, arity_mismatch_destination)
        .expect_err("arity-mismatched tuples retain outer materialization behavior");
    assert_eq!(arity_mismatch, "backend value was absent and cannot be materialized");

    let non_tuple = encode_runtime_value(
        &transport,
        &empty_backend_program(),
        process,
        &value,
        scalar,
        &mut Lanes::new(),
    )
    .expect_err("non-tuple destinations retain outer materialization behavior");
    assert_eq!(non_tuple, "backend value was absent and cannot be materialized");

    let mut identical = Lanes::new();
    encode_runtime_value(
        &transport,
        &empty_backend_program(),
        process,
        &value,
        source,
        &mut identical,
    )
    .expect("an identical layout keeps the direct lane-copy path");
    assert_eq!(
        identical.iter().map(|value| value.as_i64()).collect::<Vec<_>>(),
        [Some(1), Some(2), Some(3)]
    );
}

fn frame_with(id: ValueId, value: BackendBoundValue) -> Frame {
    let mut frame = Frame::sized(crate::compiler2::BackendExecutable::TEST_VALUE_COUNT);
    frame.insert(id, value);
    frame
}

#[test]
fn direct_callable_lanes_cannot_be_published_as_a_runtime_environment() {
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let nothing = transport.interners_mut().intern_shape(ShapeDescr::Nothing);
    let callable = transport
        .interners_mut()
        .intern_callable(crate::compiler2::transport::CallableDescr {
            function: Some(FunctionId::from_fn_id(FnId(123))),
            arity: 0,
            capture_layouts: Box::new([TransportLayout::structural(nothing)]),
        });
    let shape = transport.interners_mut().intern_shape(ShapeDescr::Callable(callable));
    let mut process = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY)
        .take_process(1)
        .unwrap();
    assert!(
        materialize_transport_value(&transport, &mut process, shape, &[]).is_err(),
        "an elided capture has no value to publish; the source construction must retain it",
    );
}

/// A callable that is called directly travels in no lane. One that has to
/// become a value is built by a construction, which publishes a lane; with
/// neither, there is nothing to hand over, captures or not, and the
/// interpreter says so by name as the native backend does.
#[test]
fn a_capture_free_callable_with_no_construction_is_refused_by_name() {
    let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let callable = transport
        .interners_mut()
        .intern_callable(crate::compiler2::transport::CallableDescr {
            function: Some(FunctionId::from_fn_id(FnId(123))),
            arity: 1,
            capture_layouts: Box::new([]),
        });
    let shape = transport.interners_mut().intern_shape(ShapeDescr::Callable(callable));
    let mut process = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY)
        .take_process(1)
        .unwrap();
    let refusal = materialize_transport_value(&transport, &mut process, shape, &[])
        .expect_err("no construction built this callable, so no value stands for it");
    assert!(refusal.contains("direct-only callable"), "{refusal}");
}

#[test]
fn backend_destructor_closure_unpack_errors_propagate() {
    let error = unpack_pending_dtor_closure(RuntimeAnyValue::null()).expect_err("non-closure destructor must fail");
    assert!(error.contains("backend dtor drain: invalid closure"), "{error}");
}

/// A direct closure edge names its target, so the call goes there whatever
/// the callee binding looks like: the binding is only where the captures
/// come from. A capture-free target asks for none, so an unbound callee and
/// an explicitly absent one are the same nothing and both reach it.
#[test]
fn a_direct_closure_edge_calls_its_named_target_from_what_the_caller_holds() {
    let mut edge = DirectClosureEdge::new(&[]);
    let key = edge.key.clone();

    assert!(matches!(
        edge.step(Frame::sized(crate::compiler2::BackendExecutable::TEST_VALUE_COUNT)),
        Ok(BackendEvalTransition::Next(BackendEvalState::Executable { executable: target, .. })) if target.key == key
    ));
    assert!(
        matches!(
            edge.step(frame_with(edge.callee, BackendBoundValue::Absent)),
            Ok(BackendEvalTransition::Next(BackendEvalState::Executable { executable: target, .. })) if target.key == key
        ),
        "a capture-free target asks for nothing, which is what an absent binding holds"
    );
}

/// A direct closure edge takes its target's captures out of the callee value.
/// A target that declares a capture lane and a callee value that carries none
/// is a plan that cannot be run, and the call says so rather than inventing a
/// capture.
#[test]
fn a_direct_closure_edge_refuses_a_callee_that_carries_none_of_the_target_captures() {
    let mut edge = DirectClosureEdge::new(&[Capture::Int]);

    let refused = edge.step(frame_with(edge.callee, BackendBoundValue::Absent));

    assert!(
        matches!(&refused, Err(error) if error.contains("carries no capture 0")),
        "a declared capture the callee does not carry is a refusal, not an invented zero: {:?}",
        refused.err()
    );
}

/// The capture types a target may declare in these tests. Only the count and
/// the lane form matter here, so one type is enough to say "a capture".
#[derive(Clone, Copy)]
enum Capture {
    Int,
}

/// One executable entry whose tail is a direct closure call naming a target
/// that declares `captures`, with an interpreter ready to step it.
struct DirectClosureEdge {
    world: World,
    runtime: IrInterpRuntime,
    transport: TransportStore,
    tel: ConfiguredTelemetry,
    program: BackendProgram,
    executable: Rc<BackendExecutable>,
    entries: [BackendEntry; 1],
    key: ExecutableKey,
    callee: ValueId,
}

impl DirectClosureEdge {
    fn new(captures: &[Capture]) -> Self {
        let mut world = World::new();
        let int = world.types_mut().int();
        let capture_tys = captures
            .iter()
            .map(|capture| match capture {
                Capture::Int => int,
            })
            .collect::<Vec<Ty>>();
        let function = world.reference_function(ModuleId::GLOBAL, "target", 0);
        let key = ExecutableKey {
            activation: ActivationKey::from_inputs(RootId::for_test(0), function, &capture_tys, world.types_mut()),
            need: ExecutableNeed::Value,
        };
        let nothing = world.intern_shape(ShapeDescr::Nothing);
        let mut executable = BackendExecutable::for_test(key.clone(), int, nothing);
        Rc::make_mut(&mut executable.abi).semantic_inputs = capture_tys
            .iter()
            .enumerate()
            .map(|(semantic_index, ty)| {
                let lane = world.intern_lane(LaneDescr {
                    ty: *ty,
                    class: TransportClass::Value,
                });
                BackendSemanticInputLayout {
                    semantic_index,
                    layout: BackendValueLayout {
                        structural: world.intern_shape(ShapeDescr::Lane(lane)),
                        carrier: TransportCarrier::Absent,
                        tys: Box::new([*ty]),
                        reprs: Box::new([AbiValueRepr::RawInt]),
                    },
                }
            })
            .collect();
        let executable = Rc::new(executable);
        let mut program = BackendProgram::empty(key.clone());
        program.add_executable(executable.clone(), world.types());

        let callee = ValueId::from_u32(0);
        let entries = [BackendEntry {
            span: Span::DUMMY,
            origin: BackendEntryOrigin::Branch,
            params: Vec::new(),
            captures: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: Vec::new(),
            tail: BackendTail::ClosureCall {
                value: ValueId::from_u32(1),
                callsite: CallSiteId::from_u32(0),
                callee,
                edge: ClosureCallEdge::Direct {
                    target: key.clone(),
                    capture_count: capture_tys.len(),
                },
                args: Vec::new(),
                dest: ControlDestination::Return,
                return_flow: None,
            },
        }];
        let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
        runtime.current_proc = runtime.process_ptr(1).unwrap();
        Self {
            world,
            runtime,
            transport: TransportStore::new(&mut crate::compiler2::Types::new()),
            tel: ConfiguredTelemetry::new(),
            program,
            executable,
            entries,
            key,
            callee,
        }
    }

    fn step(&mut self, env: Frame) -> Result<BackendEvalTransition, String> {
        step_eval_entry(
            &mut self.runtime,
            self.world.types_mut(),
            &self.transport,
            &self.tel,
            &self.program,
            &Module::default(),
            &self.executable,
            &self.entries,
            ControlEntryId::from_u32(0),
            env,
            Vec::new(),
        )
    }
}

/// A handler frame is not a value frame: a body that completes pops its
/// handler and delivers to the frame beneath. A value arriving at a handler
/// frame means a body ran past its try without popping, and the interpreter
/// refuses it rather than running the handler with a value in place of a
/// raise.
#[test]
fn a_value_cannot_be_delivered_to_a_handler_frame() {
    let mut world = crate::compiler2::World::new();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "handler_frame", 0);
    let key = ExecutableKey {
        activation: crate::compiler2::ActivationKey::from_inputs(
            crate::compiler2::RootId::for_test(0),
            function,
            &[],
            world.types_mut(),
        ),
        need: crate::compiler2::ExecutableNeed::Value,
    };
    let nothing = world.intern_shape(ShapeDescr::Nothing);
    let return_ty = world.types_mut().int();
    let mut executable = BackendExecutable::for_test(key.clone(), return_ty, nothing);
    let value = ValueId::from_u32(0);
    let handler = crate::compiler2::ControlEntryId::from_u32(0);
    executable.body = BackendBody::Clauses {
        clauses: Vec::new(),
        entries: vec![BackendEntry {
            span: crate::source::Span::DUMMY,
            origin: crate::compiler2::BackendEntryOrigin::Handler,
            params: vec![value],
            captures: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: Vec::new(),
            tail: BackendTail::Value {
                value,
                dest: ControlDestination::Return,
            },
        }],
        generated: Vec::new(),
    };
    let executable = Rc::new(executable);
    let mut program = BackendProgram::empty(key);
    program.add_executable(Rc::clone(&executable), world.types());
    let transport = TransportStore::new(&mut crate::compiler2::Types::new());
    let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
    runtime.current_proc = runtime.process_ptr(1).expect("test process");
    let Err(error) = continue_backend_value(
        &mut runtime,
        &transport,
        &program,
        BackendBoundValue::Runtime(AnyValue::Int(0)),
        vec![BackendContinuation {
            executable,
            entry: handler,
            parked: Parked::Handler(HandlerCaptures {
                slots: crate::compiler2::BackendExecutable::TEST_VALUE_COUNT,
                captures: smallvec::SmallVec::new(),
            }),
        }],
    ) else {
        panic!("a handler frame takes a raise, never a value");
    };
    assert!(error.contains("handler frame"), "{error}");
}

/// A continuation resumes at one entry and reads only that entry's captures,
/// so a frame parked behind a call holds those and nothing else.
struct CaptureEntry {
    transport: TransportStore,
    entry: BackendEntry,
}

impl CaptureEntry {
    fn new(captures: &[ValueId], physical_captures: &[ValueId]) -> Self {
        let mut transport = TransportStore::new(&mut crate::compiler2::Types::new());
        let int = crate::compiler2::Types::new().int();
        let lane = transport.interners_mut().intern_lane(LaneDescr {
            ty: int,
            class: TransportClass::Value,
        });
        let scalar = transport.interners_mut().intern_shape(ShapeDescr::Lane(lane));
        let entry = BackendEntry {
            span: Span::DUMMY,
            origin: BackendEntryOrigin::Branch,
            params: Vec::new(),
            captures: captures
                .iter()
                .map(|value| crate::compiler2::BackendEntryCapture {
                    value: *value,
                    layout: BackendValueLayout {
                        structural: scalar,
                        carrier: TransportCarrier::ValueRef(lane),
                        tys: Box::new([int]),
                        reprs: Box::new([AbiValueRepr::RawInt]),
                    },
                })
                .collect(),
            physical_captures: physical_captures.to_vec(),
            physical_params: Vec::new(),
            steps: Vec::new(),
            tail: BackendTail::Value {
                value: ValueId::from_u32(0),
                dest: ControlDestination::Return,
            },
        };
        Self { transport, entry }
    }

    fn retain(&self, frame: Frame) -> Result<Frame, String> {
        retain_continuation_captures(
            &self.transport,
            std::slice::from_ref(&self.entry),
            ControlEntryId::from_u32(0),
            frame,
            &mut InterpRan::default(),
        )
    }

    /// The frame the handler runs in when a raise reaches it.
    fn handler_frame(&self, body: &Frame) -> Result<Frame, String> {
        let captures = handler_captures(
            &self.transport,
            std::slice::from_ref(&self.entry),
            ControlEntryId::from_u32(0),
            BackendExecutable::TEST_VALUE_COUNT,
            body,
        )?;
        Ok(captures.into_frame())
    }
}

fn frame_holding(ids: &[u32]) -> Frame {
    let mut frame = Frame::sized(BackendExecutable::TEST_VALUE_COUNT);
    for id in ids {
        frame.insert(
            ValueId::from_u32(*id),
            BackendBoundValue::Runtime(AnyValue::Int(i64::from(*id))),
        );
    }
    frame
}

#[test]
fn a_parked_frame_holds_only_the_target_entrys_captures() {
    let logical = ValueId::from_u32(2);
    let physical = ValueId::from_u32(5);
    let captures = CaptureEntry::new(&[logical], &[physical, logical]);

    let retained = captures
        .retain(frame_holding(&[1, 2, 5, 7]))
        .expect("every capture is bound");

    for id in [1, 7] {
        assert!(
            retained.get(ValueId::from_u32(id)).is_none(),
            "value {id} is dead at the target, so the parked frame must not root it"
        );
    }
    assert!(matches!(
        retained.get(logical),
        Some(BackendBoundValue::Runtime(AnyValue::Int(2)))
    ));
    assert!(matches!(
        retained.get(physical),
        Some(BackendBoundValue::Runtime(AnyValue::Int(5)))
    ));
}

#[test]
fn a_try_handler_frame_is_built_from_the_captures_and_leaves_the_body_frame_whole() {
    let logical = ValueId::from_u32(2);
    let physical = ValueId::from_u32(5);
    let captures = CaptureEntry::new(&[logical], &[physical, logical]);
    let body = frame_holding(&[1, 2, 5, 7]);

    let handler = captures.handler_frame(&body).expect("every capture is bound");

    for id in [1, 7] {
        assert!(
            handler.get(ValueId::from_u32(id)).is_none(),
            "value {id} is not captured by the handler, so its frame must not hold it"
        );
        assert!(
            body.get(ValueId::from_u32(id)).is_some(),
            "the body keeps running in its own frame, so value {id} stays there"
        );
    }
    for id in [2, 5] {
        assert!(matches!(
            handler.get(ValueId::from_u32(id)),
            Some(BackendBoundValue::Runtime(AnyValue::Int(n))) if *n == i64::from(id)
        ));
        assert!(body.get(ValueId::from_u32(id)).is_some());
    }
}

#[test]
fn a_try_handler_whose_capture_is_unbound_is_refused() {
    let captures = CaptureEntry::new(&[ValueId::from_u32(2)], &[]);

    let error = captures
        .handler_frame(&frame_holding(&[1]))
        .err()
        .expect("a capture the body frame lacks cannot be parked");

    assert_eq!(error, "backend continuation capture value 2 is unavailable");
}

#[test]
fn a_continuation_whose_capture_is_unbound_is_refused() {
    let captures = CaptureEntry::new(&[ValueId::from_u32(2)], &[]);

    let error = captures
        .retain(frame_holding(&[1]))
        .err()
        .expect("a capture the frame lacks cannot be parked");

    assert_eq!(error, "backend continuation capture value 2 is unavailable");
}

/// The counts the interpreter reports for running `main` of `text`, which
/// answers `answer`.
fn interp_counts_for(text: String, answer: i64) -> InterpRan {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};

    let tel = ConfiguredTelemetry::new();
    let reported = Rc::new(std::cell::RefCell::new(Vec::new()));
    let sink = Rc::clone(&reported);
    tel.attach_raw_event1::<InterpRan, _>(&INTERP_RAN, move |_, _, _, ran| sink.borrow_mut().push(*ran));
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("interp_counts.fz".into()),
        text,
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(answer));
    let reported = reported.borrow();
    assert_eq!(reported.len(), 1, "a run reports its counts once, when it ends");
    reported[0]
}

fn interp_counts_for_list_of(n: u32) -> InterpRan {
    interp_counts_for(
        format!("def main() do\n  list = Enum.to_list(1..{n})\n  Enum.count(list)\nend\n"),
        i64::from(n),
    )
}

/// `main` takes `n` steps in a row, each the `step` of the last one's
/// result, and answers the last.
fn interp_counts_for_steps_of(n: u32, step: impl Fn(&str) -> String) -> InterpRan {
    let mut text = String::from("defp step(x), do: x + 1\n\ndef main() do\n  a0 = 0\n");
    for i in 1..=n {
        text.push_str(&format!("  a{i} = {}\n", step(&format!("a{}", i - 1))));
    }
    text.push_str(&format!("  a{n}\nend\n"));
    interp_counts_for(text, i64::from(n))
}

/// `main` makes `n` calls in a row, each taking the last one's result.
fn interp_counts_for_chain_of(n: u32) -> InterpRan {
    interp_counts_for_steps_of(n, |last| format!("step({last})"))
}

/// `main` runs `n` trys in a row, each calling `step` on the last one's
/// result.
fn interp_counts_for_try_chain_of(n: u32) -> InterpRan {
    interp_counts_for_steps_of(n, |last| {
        format!("try do\n    step({last})\n  rescue\n    ArgumentError -> 0\n  end")
    })
}

/// A call parks its caller's frame holding only what the caller reads after
/// it. Emptying the rest costs what the frame holds, not the size of the
/// function: each further call in a body empties the same number of slots,
/// however long the body already is.
#[test]
fn each_further_call_in_a_body_empties_the_same_slots() {
    let emptied = [100, 200, 300].map(|n| interp_counts_for_chain_of(n).slots_emptied);

    assert_eq!(
        emptied[2] - emptied[1],
        emptied[1] - emptied[0],
        "slots emptied by the second hundred calls and by the third: {emptied:?}"
    );
}

/// A `try` parks a handler frame holding only the handler's captures. Making
/// it costs what it holds, not the size of the function: each further try in
/// a body empties the same number of slots, however long the body already is.
#[test]
fn each_further_try_in_a_body_empties_the_same_slots() {
    let emptied = [100, 200, 300].map(|n| interp_counts_for_try_chain_of(n).slots_emptied);

    assert_eq!(
        emptied[2] - emptied[1],
        emptied[1] - emptied[0],
        "slots emptied by the second hundred trys and by the third: {emptied:?}"
    );
}

/// Building and counting a list costs the same fixed work per element, so the
/// difference between two list sizes is exact however much fixed work a run
/// carries.
#[test]
fn building_and_counting_a_list_runs_five_entries_per_element() {
    let small = interp_counts_for_list_of(100);
    let large = interp_counts_for_list_of(200);

    assert_eq!(large.entries - small.entries, 5 * 100, "control entries per element");
    assert_eq!(large.frames - small.frames, 3 * 100, "frames started per element");
    assert_eq!(large.calls - small.calls, 3 * 100, "executables called per element");
}

/// A macro run borrows the process's atom table as it stands: the number of
/// atoms the node already holds does not change how many allocations the run
/// makes.
#[test]
fn a_macro_run_makes_no_allocation_per_atom_the_node_holds() {
    use crate::compiler2::{CodeSubmission, Compiler2, RootSubmission};
    use fz_runtime::process::{AtomName, Process};

    const NODE_ATOMS: usize = 2000;
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("macro_run_atoms.fz".into()),
        text: "def zeta(), do: 1\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "zeta".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.drive_root_backend_work_starts(root).unwrap();
    let program = compiler.retained_backend_program(root);
    let mut run_on = |atoms: Vec<AtomName>| -> usize {
        let process: Process = IrInterpRuntime::fresh_with_atoms(atoms, Counting::MEMORY)
            .take_process(1)
            .unwrap();
        let (types, transport, _) = compiler.world_mut().types_transport_and_output();
        let ((_process, result), allocations) = crate::compiler2::allocation_probe::allocations_during(|| {
            run_backend_entry_on_process(
                types,
                transport,
                &tel,
                &fz_runtime::output::STDOUT_OUTPUT,
                &program,
                process,
                Vec::new(),
            )
        });
        result.expect("the entry returns its value");
        allocations
    };
    run_on(Vec::new());
    let bare = run_on(Vec::new());
    let crowded = run_on(
        (0..NODE_ATOMS)
            .map(|index| AtomName::from(format!("crowd_{index}").as_str()))
            .collect(),
    );
    assert!(
        crowded < bare + NODE_ATOMS / 10,
        "a node holding {NODE_ATOMS} atoms made {crowded} allocations against {bare} for an empty one"
    );
}

/// A thin function reference is one object for the run: materializing the
/// same function twice yields the same word, it is a literal (read-only
/// program data), and a collection and a send both leave it where it is.
#[test]
fn a_function_reference_materializes_to_one_literal_closure() {
    use fz_runtime::any_value::ClosureDenotationId;
    let denotation = ClosureDenotationId::user(0);
    let mut sender = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY)
        .take_process(1)
        .unwrap();
    let sender_ptr: *mut Process = &mut sender;
    let fn_ref = AnyValue::FnRef(FnId(5), 1, denotation);

    let first = fn_ref.as_any_value_ref(sender_ptr).unwrap();
    let second = fn_ref.as_any_value_ref(sender_ptr).unwrap();
    assert_eq!(first.raw_word(), second.raw_word(), "one object per function");
    assert!(first.is_literal(), "it is read-only program data");
    assert_ne!(
        first.raw_word(),
        AnyValue::FnRef(FnId(6), 1, denotation)
            .as_any_value_ref(sender_ptr)
            .unwrap()
            .raw_word(),
        "another function is another object"
    );

    let mut roots = [first];
    drop(sender.heap.collect(&mut roots));
    assert_eq!(roots[0].raw_word(), first.raw_word(), "a collection leaves it in place");

    let mut receiver = Process::with_node(
        std::rc::Rc::clone(&sender.node),
        std::rc::Rc::new(std::cell::RefCell::new(fz_runtime::heap::SchemaRegistry::new())),
        2,
        1000,
    );
    let view = sender.heap.view();
    let copied = fz_runtime::heap::deep_copy_any_value_ref(first, &view, &mut receiver.heap);
    assert_eq!(copied.raw_word(), first.raw_word(), "a send shares it");
}
