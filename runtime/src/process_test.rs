use super::{Disposition, ExitClass, Node, Process, ProcessState, YIELD_REASON_EXPLICIT, YIELD_REASON_REDUCTIONS};
use crate::any_value::{
    AnyValue, AnyValueRef, ClosureDenotationId, ContinuationShape, EMPTY_LIST, Stored, ValueKind,
    closure_addr_from_tagged, continuation_word_slot, list_addr_from_tagged,
};
use crate::handler_stack::Innermost;
use crate::handler_stack::handler_stack_test::push_template;
use crate::heap::{GcStats, Generation, Heap, Roots, SchemaRegistry};
use crate::park::park_test::{frame_of, leaked_site, pinned_offset};
use crate::park::{ParkRecord, ReceiveClause};
use std::cell::RefCell;
use std::ptr::null_mut;
use std::rc::Rc;

#[test]
fn node_compares_atoms_by_name_not_intern_id() {
    let node = Node::new(vec!["z".into(), "a".into(), "m".into()]);

    assert_eq!(node.cmp_atom_names(0, 1), std::cmp::Ordering::Greater);
    assert_eq!(node.cmp_atom_names(1, 2), std::cmp::Ordering::Less);
    assert_eq!(node.cmp_atom_names(2, 2), std::cmp::Ordering::Equal);
}

/// Intent: two atoms order by name whether or not they are the same atom, so
/// the answer for one id against itself needs no table read.
#[test]
fn node_orders_atom_ids_as_their_names_do() {
    let node = Node::empty();
    let names = ["", "a", "a\0", "a\0b", "eight888a", "eight888b", "é", "true", "zebra"];
    let ids: Vec<u32> = names.iter().rev().map(|name| node.intern_atom(name)).collect();
    let ids: Vec<u32> = ids.into_iter().rev().collect();
    for (i, left) in names.iter().enumerate() {
        for (j, right) in names.iter().enumerate() {
            assert_eq!(
                node.cmp_atom_ids(ids[i], ids[j]),
                left.cmp(right),
                "{left:?} vs {right:?}"
            );
        }
    }
    assert_eq!(
        node.cmp_atom_ids(u32::MAX, u32::MAX),
        std::cmp::Ordering::Equal,
        "one atom is equal to itself without a lookup"
    );
}

#[test]
fn reading_an_atom_name_shares_the_table_entry() {
    let node = Node::new(vec!["alpha".into()]);
    let interned = node.intern_atom("beta");

    let first = node.atom_name(interned).expect("interned atom has a name");
    let second = node.atom_name(interned).expect("interned atom has a name");
    assert_eq!(first, "beta");
    assert!(
        std::sync::Arc::ptr_eq(&first.0, &second.0),
        "two reads share one allocation"
    );

    let seeded = node.atom_name(0).expect("seeded atom has a name");
    assert!(std::sync::Arc::ptr_eq(&seeded.0, &node.atom_name(0).unwrap().0));
    assert_eq!(node.atom_name(99), None);
}

#[test]
fn reduction_budget_resets_and_spends() {
    let schemas = Rc::new(RefCell::new(crate::heap::SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    process.reductions_per_quantum = 3;
    process.reset_reduction_budget();

    assert_eq!(process.reductions_remaining, 3);
    process.finish_yield_report(-1, YIELD_REASON_REDUCTIONS);
    assert_eq!(process.reductions_remaining, -1);
    assert_eq!(process.counters.reductions_executed, 4);
    assert_eq!(process.counters.reduction_yields, 1);
    assert_eq!(process.yield_reasons & YIELD_REASON_REDUCTIONS, YIELD_REASON_REDUCTIONS);
}

#[test]
fn finish_yield_report_charges_only_reduction_exhaustion() {
    let schemas = Rc::new(RefCell::new(crate::heap::SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    process.reductions_per_quantum = 10;
    process.reset_reduction_budget();

    process.finish_yield_report(3, YIELD_REASON_REDUCTIONS);

    assert_eq!(process.reductions_remaining, 3);
    assert_eq!(process.counters.reductions_executed, 7);
    assert_eq!(process.counters.reduction_yields, 1);
    assert_eq!(process.yield_reasons, YIELD_REASON_REDUCTIONS);
}

#[test]
fn reset_reduction_budget_clears_yield_reasons() {
    let schemas = Rc::new(RefCell::new(crate::heap::SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    process.reductions_per_quantum = 5;
    process.reductions_remaining = 0;
    process.yield_reasons = YIELD_REASON_REDUCTIONS;

    process.reset_reduction_budget();

    assert_eq!(process.reductions_remaining, 5);
    assert_eq!(process.yield_reasons, 0);
}

fn int_list(heap: &mut Heap, head: i64) -> AnyValueRef {
    let bits = heap.alloc_list_cons_slot(AnyValue::int(head), EMPTY_LIST);
    AnyValueRef::from_heap_object(ValueKind::LIST, list_addr_from_tagged(bits).expect("list addr")).expect("list ref")
}

/// A continuation holding `list` as its one ref word, as a clause body does.
fn closure_capturing(process: &mut Process, list: AnyValueRef) -> AnyValueRef {
    let shape = ContinuationShape {
        words: 1,
        refs: 1,
        pairs: 0,
    };
    let bits = process.heap.alloc_continuation(shape, 0);
    let closure = closure_addr_from_tagged(bits).expect("closure addr");
    unsafe { continuation_word_slot(closure, 0).write(list.raw_word()) };
    AnyValueRef::from_heap_object(ValueKind::CLOSURE, closure).expect("closure ref")
}

fn list_head(list: AnyValueRef) -> i64 {
    unsafe { (*(list.list_addr().expect("list addr") as *const crate::any_value::ListCons)).head_value() }.raw() as i64
}

fn captured_list(closure: AnyValueRef) -> AnyValueRef {
    let word = unsafe { continuation_word_slot(closure.closure_addr().expect("closure addr"), 0).read() };
    AnyValueRef::from_raw_word(word).expect("a captured list stays a ref")
}

/// Matches a message whose list head equals the pinned list's head.
extern "C" fn pinned_head_matcher(word: u64, kind: u64, pinned: *const Stored, _out: *mut Stored) -> u32 {
    // SAFETY: the site this matcher serves pins one value.
    let pinned = unsafe { *pinned }.heap_ref();
    let msg = Stored { word, kind }.heap_ref();
    u32::from(list_head(msg) == list_head(pinned))
}

/// Park on a one-clause receive whose frame captures `capture` and pins `pinned`.
fn park_on(process: &mut Process, capture: AnyValueRef, pinned: AnyValueRef) {
    let clause = ReceiveClause {
        code: 0x10,
        projector: None,
        root_count: 0,
        argument_count: 0,
    };
    let frame = frame_of(&mut process.region, &[capture], &[Stored::of_ref(pinned)], &[]);
    process.delivery.borrow_mut().install_park(ParkRecord {
        site: leaked_site(pinned_head_matcher, None, 1, pinned_offset(1, 0), &[clause]),
        frame,
        after_deadline_ms: None,
        after_timer_id: None,
    });
}

/// The list a receive frame captures behind its outer continuation.
fn frame_capture(frame: AnyValueRef) -> AnyValueRef {
    let word = unsafe { continuation_word_slot(frame.closure_addr().expect("frame addr"), 1).read() };
    AnyValueRef::from_raw_word(word).expect("a captured list stays a ref")
}

/// A collection moves everything the process holds into its heap: the
/// runnable closure, the capture and pinned value of the parked receive's frame (which stays in its region) and the caller's transient values; the mailbox is no root. Each is
/// forwarded and still reads as it did, so the parked receive still matches.
#[test]
fn collect_forwards_every_root_a_parked_process_holds() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let pinned = int_list(&mut process.heap, 1);
    let body_capture = int_list(&mut process.heap, 2);
    let runnable_capture = int_list(&mut process.heap, 4);
    let mailbox_message = int_list(&mut process.heap, 5);
    let mut transient = [int_list(&mut process.heap, 6)];
    let runnable = closure_capturing(&mut process, runnable_capture);
    park_on(&mut process, body_capture, pinned);
    let frame = process.delivery.borrow().park().expect("parked").frame;
    process.set_runnable_closure(runnable);
    let (segment, mailbox_message) = crate::sched::gift_copy_one(&mut process.heap, Stored::of_ref(mailbox_message));
    process.mailbox.push(mailbox_message, segment);
    let before = (
        pinned.list_addr().unwrap(),
        frame,
        runnable,
        mailbox_message.heap_ref().list_addr().unwrap(),
        transient[0].list_addr().unwrap(),
    );

    let stats = process.collect_stats(&mut transient);

    let delivery = process.delivery.borrow_mut();
    let park = delivery.park().expect("still parked");
    assert_eq!(
        park.frame, before.1,
        "the parked frame is a frame of the region and stays where it is"
    );
    assert_ne!(process.runnable_closure(), Some(before.2), "runnable closure moved");
    assert_eq!(
        process.mailbox.front().unwrap().heap_ref().list_addr().unwrap(),
        before.3,
        "a message waiting in the mailbox is no root and stays where it is"
    );
    assert_ne!(transient[0].list_addr().unwrap(), before.4, "transient value moved");
    assert_ne!(
        frame_capture(park.frame).list_addr().unwrap(),
        before.0,
        "pinned and captured lists moved"
    );
    assert_eq!(list_head(frame_capture(park.frame)), 2);
    assert_eq!(
        list_head(captured_list(process.runnable_closure().expect("runnable"))),
        4
    );
    assert_eq!(list_head(process.mailbox.front().unwrap().heap_ref()), 5);
    assert_eq!(list_head(transient[0]), 6);
    let probe = int_list(&mut process.heap, 1);
    assert!(
        unsafe {
            park.try_match(null_mut(), Stored::of_ref(probe), &mut crate::park::Roots::new())
                .is_some()
        },
        "the moved pinned value still matches"
    );
    assert_eq!(
        stats.copied_objects, 5,
        "the runnable closure, the frame's capture and pinned value and the transient value moved; the frame itself and the mailbox's message were not copied"
    );
}

#[test]
fn handlers_pop_innermost_first() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let capture = int_list(&mut process.heap, 1);
    let template = closure_capturing(&mut process, capture);
    push_template(&mut process.handlers, template.closure_addr().unwrap());
    process.push_interpreter_handler();

    assert_eq!(process.handlers.depth(), 2);
    assert_eq!(process.handlers.innermost(), Some(Innermost::Interpreter));
    process.pop_handler();
    assert!(
        matches!(process.handlers.innermost(), Some(Innermost::Compiled(_))),
        "the compiled handler is innermost again"
    );
    process.pop_handler();
    assert_eq!(process.handlers.innermost(), None);
}

#[test]
#[should_panic(expected = "a try body completes under the handler it pushed")]
fn popping_without_a_handler_is_a_compiler_defect() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    process.pop_handler();
}

/// What a compiled handler captures is a root: a collection while a `try`
/// body runs moves the values its record holds and writes them back into the
/// record, and the interpreter's record holds nothing to move. The record
/// itself lives on the handler stack, so nothing else moves.
#[test]
fn collect_forwards_what_every_compiled_handler_captures() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let capture = int_list(&mut process.heap, 11);
    let template = closure_capturing(&mut process, capture);
    push_template(&mut process.handlers, template.closure_addr().unwrap());
    process.push_interpreter_handler();

    let stats = process.collect_stats(&mut []);

    assert_eq!(process.handlers.depth(), 2, "both records keep their places");
    process.pop_handler();
    let Some(Innermost::Compiled(image)) = process.handlers.innermost() else {
        panic!("the compiled record is below the interpreter's");
    };
    let moved = AnyValueRef::from_heap_object(ValueKind::CLOSURE, image).unwrap();
    assert_ne!(captured_list(moved), capture, "the captured list moved");
    assert_eq!(list_head(captured_list(moved)), 11);
    assert_eq!(
        stats.copied_objects, 1,
        "the captured list is everything the collection moves"
    );
}

/// A receive with no `after` has a null after body and a running process has
/// no park record: neither contributes a root.
#[test]
fn collect_roots_only_what_the_process_holds() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let capture = int_list(&mut process.heap, 7);
    let runnable = closure_capturing(&mut process, capture);
    process.set_runnable_closure(runnable);

    let running = process.collect_stats(&mut []);
    assert_eq!(
        running.copied_objects, 2,
        "the runnable closure and its capture are everything the collection moves"
    );
    assert_eq!(
        list_head(captured_list(process.runnable_closure().expect("runnable"))),
        7
    );

    let pinned = int_list(&mut process.heap, 8);
    let body_capture = int_list(&mut process.heap, 9);
    park_on(&mut process, body_capture, pinned);
    let parked = process.collect_stats(&mut []);
    assert_eq!(
        parked.copied_objects, 2,
        "the frame's capture and its pinned value move; the frame stays and the runnable closure is already kept"
    );
}

/// How a quantum ended is read off the process: runnable means it
/// yielded, blocked means it parked, anything else means it halted.
#[test]
fn quantum_end_is_read_off_the_process_state() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let capture = int_list(&mut process.heap, 7);
    let runnable = closure_capturing(&mut process, capture);
    process.set_runnable_closure(runnable);
    process.state = ProcessState::Running;
    assert_eq!(process.quantum_end(), Disposition::Requeue);
    process.state = ProcessState::Blocked;
    assert_eq!(process.quantum_end(), Disposition::Parked);
    process.state = ProcessState::Running;
    process.take_runnable_closure();
    assert_eq!(process.quantum_end(), Disposition::Exited);
}

/// A closure standing in for a scheduler continuation or a handler.
fn a_closure(process: &mut Process) -> AnyValueRef {
    let capture = int_list(&mut process.heap, 1);
    closure_capturing(process, capture)
}

fn a_process() -> Process {
    Process::new(Rc::new(RefCell::new(SchemaRegistry::new())))
}

/// Runs one quantum whose code does `unwind` each time it is entered, and
/// returns the closures it was entered with.
fn entries_of_a_quantum(process: &mut Process, mut unwind: impl FnMut(&mut Process, usize)) -> Vec<AnyValueRef> {
    let first = a_closure(process);
    let mut entered = Vec::new();
    process.run_quantum(first, |process, closure| {
        unwind(process, entered.len());
        entered.push(closure);
    });
    assert_eq!(entered[0], first);
    entered
}

#[test]
fn a_delivered_handler_continues_the_quantum_without_the_scheduler() {
    let mut process = a_process();
    let handler = a_closure(&mut process);
    process.reductions_remaining = 17;

    let entered = entries_of_a_quantum(&mut process, |process, entry| {
        if entry == 0 {
            process.deliver_handler(handler);
        }
    });

    assert_eq!(entered.len(), 2, "the handler ran in the same quantum");
    assert_eq!(entered[1], handler);
    assert!(!process.has_delivered_handler(), "the handler was taken");
    assert!(process.runnable.is_none(), "nothing was queued for the scheduler");
    assert_eq!(process.reductions_remaining, 17, "the budget is not reset");
}

#[test]
fn a_handler_that_yields_hands_the_process_back_to_the_scheduler() {
    let mut process = a_process();
    let handler = a_closure(&mut process);
    let continuation = a_closure(&mut process);

    let entered = entries_of_a_quantum(&mut process, |process, entry| match entry {
        0 => process.deliver_handler(handler),
        _ => {
            process.set_runnable_closure(continuation);
            process.finish_yield_report(0, YIELD_REASON_REDUCTIONS);
        }
    });

    assert_eq!(entered.len(), 2);
    assert_eq!(process.runnable_closure(), Some(continuation));
}

#[test]
fn a_reduction_yield_hands_the_process_back_to_the_scheduler() {
    let mut process = a_process();
    let continuation = a_closure(&mut process);

    let entered = entries_of_a_quantum(&mut process, |process, _| {
        process.set_runnable_closure(continuation);
        process.finish_yield_report(0, YIELD_REASON_REDUCTIONS);
    });

    assert_eq!(entered.len(), 1);
    assert_eq!(process.runnable_closure(), Some(continuation));
    assert_eq!(process.counters.reduction_yields, 1);
}

#[test]
fn an_explicit_yield_hands_the_process_back_to_the_scheduler() {
    let mut process = a_process();
    let continuation = a_closure(&mut process);

    let entered = entries_of_a_quantum(&mut process, |process, _| {
        process.set_runnable_closure(continuation);
        process.finish_yield_report(10, YIELD_REASON_EXPLICIT);
    });

    assert_eq!(entered.len(), 1);
    assert_eq!(process.runnable_closure(), Some(continuation));
}

#[test]
fn a_park_hands_the_process_back_to_the_scheduler() {
    let mut process = a_process();

    let entered = entries_of_a_quantum(&mut process, |process, _| process.state = ProcessState::Blocked);

    assert_eq!(entered.len(), 1);
    assert!(process.runnable.is_none());
    assert_eq!(process.state, ProcessState::Blocked);
}

#[test]
fn a_failure_hands_the_process_back_to_the_scheduler() {
    let mut process = a_process();

    let entered = entries_of_a_quantum(&mut process, |process, _| {
        process.end_with(ExitClass::Error, Stored::of(AnyValue::int(0)))
    });

    assert_eq!(entered.len(), 1);
    assert!(process.ended_in_failure());
}

#[test]
fn collect_forwards_a_delivered_handler() {
    let mut process = a_process();
    let capture = int_list(&mut process.heap, 21);
    let handler = closure_capturing(&mut process, capture);
    process.deliver_handler(handler);

    let stats = process.collect_stats(&mut []);

    let moved = process.delivered.expect("the handler stays delivered").as_ref();
    assert_ne!(moved, handler);
    assert_eq!(list_head(captured_list(moved)), 21);
    assert_eq!(
        stats.copied_objects, 2,
        "the delivered handler and its capture are everything the collection moves"
    );
}

/// A thin callable is one object: asking the node for the same code under the
/// same header twice returns the same word, and a different code word is a
/// different object.
#[test]
fn a_node_keeps_one_static_closure_per_header_and_code_word() {
    let node = Node::empty();
    let denotation = ClosureDenotationId::user(0);

    let first = node.static_closure(denotation, 1, 7);
    assert_eq!(first.raw_word(), node.static_closure(denotation, 1, 7).raw_word());
    assert_ne!(first.raw_word(), node.static_closure(denotation, 1, 8).raw_word());
    assert_ne!(first.raw_word(), node.static_closure(denotation, 2, 7).raw_word());
}

/// The static closure reads exactly as a heap closure with no captures does:
/// kind, arity, zero captures, its code word, 16-aligned, and a literal ref
/// so the collector and deep copy treat it as read-only program data.
#[test]
fn a_static_closure_reads_as_a_literal_closure_with_no_captures() {
    let node = Node::empty();
    let word = node.static_closure(ClosureDenotationId::user(0), 3, 42);

    assert!(word.is_literal());
    assert_eq!(word.tag(), ValueKind::CLOSURE);
    let addr = word.addr();
    assert_eq!(addr as usize % 16, 0);
    unsafe {
        assert_eq!(crate::any_value::closure_arity(addr), 3);
        assert_eq!(crate::any_value::closure_captured_count(addr), 0);
        assert_eq!(crate::any_value::closure_fn_ptr(addr), 42);
    }
}

/// A static bitstring reads exactly as a heap bitstring does, and is one
/// 16-aligned literal object per distinct value: the same bytes at another bit
/// length are another value.
#[test]
fn a_node_keeps_one_static_bitstring_per_value_and_it_reads_as_a_literal_bitstring() {
    let node = Node::empty();

    let word = node.static_bitstring(b"hello", 40);

    assert!(word.is_literal());
    assert_eq!(word.tag(), ValueKind::BITSTRING);
    assert_eq!(word.addr() as usize % 16, 0);
    let addr = word.addr();
    unsafe {
        assert_eq!(crate::any_value::bitstring_bit_len(addr), 40);
        let bytes = std::slice::from_raw_parts(crate::any_value::bitstring_bytes_ptr(addr), 6);
        assert_eq!(bytes, b"hello\0", "the bytes, then the NUL a C string reader stops at");
    }
    assert_eq!(word.raw_word(), node.static_bitstring(b"hello", 40).raw_word());
    assert_ne!(word.raw_word(), node.static_bitstring(b"hello", 39).raw_word());
    assert_ne!(word.raw_word(), node.static_bitstring(b"world", 40).raw_word());
}

/// A collection leaves a literal closure where it is, and a deep copy shares
/// it instead of copying: every holder sees the one object.
#[test]
fn a_collection_leaves_a_static_closure_in_place_and_a_deep_copy_shares_it() {
    let node = Rc::new(Node::empty());
    let word = node.static_closure(ClosureDenotationId::user(0), 0, 9);
    let mut process = Process::with_node(Rc::clone(&node), Rc::new(RefCell::new(SchemaRegistry::new())), 1, 1000);

    let mut roots = [word];
    process.heap.collect_stats(&mut roots);
    assert_eq!(roots[0].raw_word(), word.raw_word(), "a collection does not move it");

    let mut receiver = Process::with_node(node, Rc::new(RefCell::new(SchemaRegistry::new())), 2, 1000);
    let view = process.heap.view();
    let copied = crate::heap::deep_copy_any_value_ref(word, &view, &mut receiver.heap);
    assert_eq!(copied.raw_word(), word.raw_word(), "a send shares it");
}

/// Intent: atoms order by name, byte for byte, whether the first eight bytes
/// settle it or the names agree that far.
#[test]
fn atoms_order_by_name_within_and_beyond_their_first_eight_bytes() {
    let node = Node::empty();
    let names = [
        "",
        "a",
        "ab",
        "b",
        "eight888",
        "eight888a",
        "eight888b",
        "eight889",
        "é",
        "zebra",
    ];
    let ids: Vec<u32> = names.iter().rev().map(|name| node.intern_atom(name)).collect();
    let ids: Vec<u32> = ids.into_iter().rev().collect();
    for (i, left) in names.iter().enumerate() {
        for (j, right) in names.iter().enumerate() {
            assert_eq!(
                node.cmp_atom_names(ids[i], ids[j]),
                left.cmp(right),
                "{left} vs {right}"
            );
        }
    }
}

impl Process {
    /// Collect and keep what the collection measured, releasing its from-space.
    pub(crate) fn collect_stats(&mut self, transient: &mut (impl Roots + ?Sized)) -> GcStats {
        let collected = self.collect(transient);
        *collected.stats()
    }
}

/// Intent: a process that ends while storage made for it still waits, one
/// gift in its in-queue and one message in its mailbox, gives every block back
/// to the pool. The gift and the message each own their block, so nothing
/// about the order the process's members are dropped in decides it.
#[test]
fn a_dropped_process_gives_back_a_queued_gift_and_an_unread_message() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut sender = Process::new(schemas.clone());
    let pooled_before = crate::heap::pool_outstanding_blocks();
    {
        let mut process = Process::new(schemas);
        let queued = int_list(&mut sender.heap, 7);
        let (segment, queued) = crate::sched::gift_copy_one(&mut sender.heap, Stored::of_ref(queued));
        process.delivery.borrow_mut().push_gift(crate::sched::Gift {
            segment,
            payload: crate::sched::GiftPayload::Message(queued),
        });
        let unread = int_list(&mut sender.heap, 8);
        let (segment, unread) = crate::sched::gift_copy_one(&mut sender.heap, Stored::of_ref(unread));
        process.mailbox.push(unread, segment);
        int_list(&mut process.heap, 9);
        assert!(
            crate::heap::pool_outstanding_blocks() >= pooled_before + 2,
            "the gift and the message each hold a block of their own"
        );
    }
    assert_eq!(crate::heap::pool_outstanding_blocks(), pooled_before);
}

/// A frame of the process's region holding `list` as its second ref, behind an
/// outer continuation `outer`, and an int pair after them.
fn region_frame(process: &mut Process, outer: AnyValueRef, list: AnyValueRef) -> *mut u8 {
    let shape = ContinuationShape {
        words: 4,
        refs: 2,
        pairs: 1,
    };
    let frame = process.region.push(shape.size());
    unsafe {
        (frame as *mut u64).write(shape.header_word(0));
        continuation_word_slot(frame, 0).write(outer.raw_word());
        continuation_word_slot(frame, 1).write(list.raw_word());
        continuation_word_slot(frame, 2).write(AnyValue::int(7).raw());
        continuation_word_slot(frame, 3).write(ValueKind::INT.tag() as u64);
    }
    frame
}

fn frame_ref(frame: *mut u8) -> AnyValueRef {
    AnyValueRef::from_heap_object(ValueKind::CLOSURE, frame).expect("a frame ref")
}

fn frame_slot(frame: *mut u8, word: usize) -> u64 {
    unsafe { continuation_word_slot(frame, word).read() }
}

/// Intent: a frame of the region is a root that is walked, not an object that
/// is moved. The slots of every live frame are forwarded where they are, the
/// frame stays at its address, and a chain of frames through slot 0 is left
/// alone.
#[test]
fn a_collection_forwards_the_slots_of_live_region_frames_and_moves_no_frame() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    let low = int_list(&mut process.heap, 11);
    let high = int_list(&mut process.heap, 22);
    let lower_frame = region_frame(&mut process, empty_list_ref(), low);
    let upper_frame = region_frame(&mut process, frame_ref(lower_frame), high);
    let old_low = frame_slot(lower_frame, 1);
    let old_high = frame_slot(upper_frame, 1);

    drop(process.collect(&mut [] as &mut [AnyValueRef; 0]));

    for (frame, old, head) in [(lower_frame, old_low, 11), (upper_frame, old_high, 22)] {
        assert_ne!(frame_slot(frame, 1), old, "the list the frame holds moved");
        assert_eq!(
            list_head(AnyValueRef::from_raw_word(frame_slot(frame, 1)).unwrap()),
            head
        );
        assert_eq!(
            frame_slot(frame, 2),
            AnyValue::int(7).raw(),
            "a scalar pair is left as it is"
        );
    }
    assert_eq!(
        frame_slot(upper_frame, 0),
        frame_ref(lower_frame).raw_word(),
        "a frame's outer continuation is a frame of the region and does not move"
    );
    assert!(process.region.contains(lower_frame as u64) && process.region.contains(upper_frame as u64));
}

/// Intent: a major collection that finds a frame in a chunk lying in the heap
/// range neither moves nor scans it as an object: the frame keeps its address
/// and its header (the walk marks the low nibble), and its slots are forwarded in place.
#[test]
fn a_major_collection_forwards_the_slots_of_a_region_frame_whose_chunk_is_in_the_heap_range() {
    use crate::heap::{Generation, arena::range};
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    let bits = (0..4000).fold(EMPTY_LIST, |tail, head| {
        process.heap.alloc_list_cons_slot(AnyValue::int(head), tail)
    });
    let list = AnyValueRef::from_heap_object(ValueKind::LIST, list_addr_from_tagged(bits).expect("list addr"))
        .expect("list ref");
    let frame = region_frame(&mut process, empty_list_ref(), list);
    assert!(
        range().in_region_chunk(frame),
        "the frame's chunk is a region chunk of the range"
    );
    let header = unsafe { (frame as *const u64).read() };
    let old = frame_slot(frame, 1);

    drop(process.collect(&mut [] as &mut [AnyValueRef; 0]));
    let before_major = frame_slot(frame, 1);
    let stats = process.collect_stats(&mut [] as &mut [AnyValueRef; 0]);

    assert_eq!(stats.generation, Generation::Major);
    assert_ne!(before_major, old, "the first collection moved the list");
    assert_ne!(
        frame_slot(frame, 1),
        before_major,
        "the major collection moved it again"
    );
    assert_eq!(
        list_head(AnyValueRef::from_raw_word(frame_slot(frame, 1)).unwrap()),
        3999
    );
    assert_eq!(
        unsafe { (frame as *const u64).read() } >> 4,
        header >> 4,
        "the frame is not an object: nothing overwrote its header but the walked mark in its low nibble"
    );
    assert!(process.region.contains(frame as u64));
}

/// Intent: a frame above the top is dead and its words are not read, so a
/// collection leaves what they name alone.
#[test]
fn a_collection_does_not_read_a_frame_above_the_regions_top() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    let live = int_list(&mut process.heap, 1);
    let dead = int_list(&mut process.heap, 2);
    let live_frame = region_frame(&mut process, empty_list_ref(), live);
    let dead_frame = region_frame(&mut process, frame_ref(live_frame), dead);
    process.region.release(dead_frame);
    let stale = frame_slot(dead_frame, 1);

    drop(process.collect(&mut [] as &mut [AnyValueRef; 0]));

    assert_eq!(frame_slot(dead_frame, 1), stale, "a dead frame's slot is not rewritten");
    assert_ne!(frame_slot(live_frame, 1), live.raw_word());
}

/// Intent: a heap frame whose outer continuation is a region frame keeps that
/// reference through a collection, and a region frame whose outer continuation
/// is a heap frame sees it forwarded: the two kinds point at each other.
#[test]
fn heap_frames_and_region_frames_point_at_each_other_through_slot_zero() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    let list = int_list(&mut process.heap, 5);
    let heap_frame = closure_capturing(&mut process, list);
    let region_one = region_frame(&mut process, heap_frame, list);
    // A heap frame that names the region frame as its outer continuation.
    let body = closure_capturing(&mut process, frame_ref(region_one));
    process.runnable = Some(super::ClosureRef::new(body));
    let before = frame_slot(region_one, 0);

    drop(process.collect(&mut [] as &mut [AnyValueRef; 0]));

    let body_after = process.runnable.expect("still runnable").as_ref();
    assert_eq!(
        frame_slot(body_after.closure_addr().unwrap(), 0),
        frame_ref(region_one).raw_word(),
        "the heap frame still names the region frame"
    );
    assert_ne!(
        frame_slot(region_one, 0),
        before,
        "the region frame's heap outer continuation was forwarded"
    );
}

fn empty_list_ref() -> AnyValueRef {
    AnyValueRef::from_raw_word(EMPTY_LIST).expect("the empty list is a ref")
}

/// Intent: the bytes of a process's live region frames weigh on its collection
/// budget as the bytes of those frames did when they were heap objects: a
/// process holding N live region bytes after a collection waits for N more
/// young bytes before the next one, and the collection reports them live.
#[test]
fn the_collection_budget_after_a_collection_includes_the_live_region_bytes() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    let list = int_list(&mut process.heap, 1);
    let mut outer = empty_list_ref();
    for _ in 0..1500 {
        outer = frame_ref(region_frame(&mut process, outer, list));
    }
    let region_bytes = process.region.live_bytes() as u64;
    assert!(region_bytes > 8 * 4096, "the region outweighs the budget floor");

    let first = *process.collect(&mut [] as &mut [AnyValueRef; 0]).stats();
    assert!(first.live_bytes >= region_bytes, "the region's frames are live bytes");
    let second = *process.collect(&mut [] as &mut [AnyValueRef; 0]).stats();

    assert!(
        second.young_budget >= region_bytes,
        "the budget {} is at least the region's {region_bytes} bytes",
        second.young_budget
    );
}

/// A young list of `cells` cells headed `head`: enough of them held by frames
/// and the heap is more than twice what the first collection leaves, so the
/// next collection is a major one.
fn long_list(heap: &mut Heap, head: i64, cells: usize) -> AnyValueRef {
    let mut tail = EMPTY_LIST;
    for _ in 1..cells {
        tail = heap.alloc_list_cons_slot(AnyValue::int(0), tail);
    }
    let bits = heap.alloc_list_cons_slot(AnyValue::int(head), tail);
    AnyValueRef::from_heap_object(ValueKind::LIST, list_addr_from_tagged(bits).expect("list addr")).expect("list ref")
}

/// A frame pushed on the process's region that captures a young list headed `head`.
fn push_frame_holding(process: &mut Process, head: i64) -> AnyValueRef {
    let list = long_list(&mut process.heap, head, 8);
    frame_of(&mut process.region, &[list], &[], &[])
}

/// The head of the list `frame` captures.
fn held_head(frame: AnyValueRef) -> i64 {
    list_head(frame_capture(frame))
}

/// Where the list `frame` captures lies now.
fn held_address(frame: AnyValueRef) -> usize {
    frame_capture(frame).list_addr().expect("a captured list") as usize
}

/// Collect and answer the statistics of a minor collection.
fn collect_minor(process: &mut Process) -> GcStats {
    let stats = process.collect_stats(&mut []);
    assert_eq!(stats.generation, crate::heap::Generation::Minor);
    stats
}

/// Collect and answer the statistics of a major collection. A heap's first
/// collection is minor, and the next is major while the lists and frames it
/// holds are more than twice what its last major collection left.
fn collect_major(process: &mut Process) -> GcStats {
    let stats = process.collect_stats(&mut []);
    assert_eq!(stats.generation, crate::heap::Generation::Major);
    stats
}

/// How many frames of two slot words fit a chunk: the bound on the frames a
/// minor collection reads and passes over.
const FRAMES_PER_CHUNK: u64 = ((crate::region::REGION_CHUNK_BYTES - 48) / 32) as u64;

/// Intent: a minor collection beneath a deep stack walks the frames pushed
/// since the last collection, not the whole stack: its cost follows the
/// frames that can hold something young, and it reads at most one chunk of the
/// frames it passes over.
#[test]
fn a_minor_collection_walks_the_frames_pushed_since_the_last_collection_not_the_stack() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let mut frames: Vec<_> = (0..2000).map(|i| push_frame_holding(&mut process, i)).collect();

    let first = collect_minor(&mut process);
    assert_eq!(first.root_frames, 2000, "nothing was walked yet");
    assert_eq!(first.root_frames_passed_over, 0);
    let major = collect_major(&mut process);
    assert_eq!(major.root_frames, 2000, "a major collection walks them all again");

    frames.extend((2000..2007).map(|i| push_frame_holding(&mut process, i)));
    let minor = collect_minor(&mut process);
    assert_eq!(minor.root_frames, 7, "the seven frames pushed since");
    assert!(
        minor.root_frames_passed_over <= FRAMES_PER_CHUNK,
        "the walk reads at most the frames of one chunk it passes over, read {}",
        minor.root_frames_passed_over
    );
    for (i, frame) in frames.iter().enumerate() {
        assert_eq!(held_head(*frame), i as i64, "frame {i} still holds its list");
    }
}

/// Intent: frames popped from beneath a walked region and pushed again in the
/// same chunk are walked afresh: what they hold is young, and survives the next
/// minor collection with its value.
#[test]
fn frames_pushed_where_walked_frames_were_popped_are_walked_and_their_young_referents_survive() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let mut frames: Vec<_> = (0..40).map(|i| push_frame_holding(&mut process, i)).collect();
    collect_minor(&mut process);
    collect_major(&mut process);
    let kept = 30;
    process.region.release(frames[kept].closure_addr().unwrap());
    frames.truncate(kept);
    frames.extend((100..110).map(|i| push_frame_holding(&mut process, i)));
    let young: Vec<_> = frames[kept..].iter().map(|frame| held_address(*frame)).collect();

    let stats = collect_minor(&mut process);

    assert_eq!(stats.root_frames, 10, "the ten new frames and no other");
    for (frame, before) in frames[kept..].iter().zip(young) {
        assert_ne!(held_address(*frame), before, "a young list is moved by the collection");
    }
    let heads: Vec<_> = frames.iter().map(|frame| held_head(*frame)).collect();
    let expected: Vec<_> = (0..30).chain(100..110).collect();
    assert_eq!(heads, expected);
}

/// Intent: a receive's outcome frame is built in the place of the parked frame
/// the last collection walked, and it holds the message just taken, which is
/// young: the next minor collection walks the outcome frame and keeps the
/// message.
#[test]
fn a_receive_outcome_built_in_a_walked_frames_place_is_walked_and_keeps_its_young_message() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let below: Vec<_> = (0..20).map(|i| push_frame_holding(&mut process, i)).collect();
    let captured = int_list(&mut process.heap, 500);
    let clause = ReceiveClause {
        code: 0x10,
        projector: None,
        root_count: 1,
        argument_count: 1,
    };
    let frame = frame_of(&mut process.region, &[captured], &[], &[]);
    let site = leaked_site(pinned_head_matcher, None, 0, pinned_offset(1, 0), &[clause]);
    process.delivery.borrow_mut().install_park(ParkRecord {
        site,
        frame,
        after_deadline_ms: None,
        after_timer_id: None,
    });
    let parked = collect_minor(&mut process);
    assert_eq!(parked.root_frames, 21, "the parked frame is walked with the rest");
    collect_major(&mut process);

    let park = process.delivery.borrow_mut().take_park().expect("parked");
    let message = int_list(&mut process.heap, 777);
    let outcome = park.outcome_closure(&mut process, 0, &[Stored::of_ref(message)]);
    assert_eq!(
        outcome.closure_addr(),
        frame.closure_addr(),
        "the outcome takes the parked frame's place"
    );
    let message_before = message.list_addr().unwrap();

    let after = collect_minor(&mut process);

    assert_eq!(after.root_frames, 1, "the outcome frame alone is new");
    assert_eq!(held_head(outcome), 500, "the captured list");
    let message_word = unsafe { continuation_word_slot(outcome.closure_addr().unwrap(), 2).read() };
    let message_after = Stored {
        word: message_word,
        kind: ValueKind::LIST.tag() as u64,
    }
    .heap_ref();
    assert_ne!(
        message_after.list_addr().unwrap(),
        message_before,
        "the message was moved"
    );
    assert_eq!(list_head(message_after), 777);
    for (i, frame) in below.iter().enumerate() {
        assert_eq!(held_head(*frame), i as i64);
    }
}

/// Intent: a raise drops the frames above its handler's outer continuation and
/// pushes the handler's frame there; the frames beneath stay walked, the
/// handler's frame is new, and the exception value it holds survives.
#[test]
fn a_raise_resets_the_region_and_the_handler_frame_it_pushes_is_walked() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let frames: Vec<_> = (0..10).map(|i| push_frame_holding(&mut process, i)).collect();
    collect_minor(&mut process);
    collect_major(&mut process);
    let outer = frames[4];
    // SAFETY: `outer` is a live frame of the region.
    unsafe { process.region.retain_through(outer.closure_addr().unwrap()) };
    let image = closure_capturing(&mut process, outer);
    let raised = int_list(&mut process.heap, 4242);
    // SAFETY: `image` is outside the region, and its first ref is the outer continuation.
    let handler = unsafe {
        crate::park::materialize_outcome_frame(
            &mut process.region,
            image.closure_addr().unwrap(),
            0,
            &[Stored::of_ref(raised)],
        )
    };
    let raised_before = raised.list_addr().unwrap();

    let stats = collect_minor(&mut process);

    assert_eq!(stats.root_frames, 1, "the handler's frame alone is new");
    let word = unsafe { continuation_word_slot(handler, 1).read() };
    let raised_after = Stored {
        word,
        kind: ValueKind::LIST.tag() as u64,
    }
    .heap_ref();
    assert_ne!(raised_after.list_addr().unwrap(), raised_before);
    assert_eq!(list_head(raised_after), 4242);
    for (i, frame) in frames[..5].iter().enumerate() {
        assert_eq!(held_head(*frame), i as i64);
    }
}

/// Intent: a major collection moves every object, so it forwards every frame's
/// slots whether or not minor collections have walked the frame: the lists of
/// frames walked earlier move, and read as they did.
#[test]
fn a_major_collection_after_minor_ones_forwards_every_frames_slots() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let mut frames: Vec<_> = (0..300).map(|i| push_frame_holding(&mut process, i)).collect();
    collect_minor(&mut process);
    collect_major(&mut process);
    let mut pushed = 300;
    let major = loop {
        frames.extend((pushed..pushed + 20).map(|i| push_frame_holding(&mut process, i)));
        pushed += 20;
        let before: Vec<_> = frames.iter().map(|frame| held_address(*frame)).collect();
        let stats = process.collect_stats(&mut []);
        if stats.generation == crate::heap::Generation::Major {
            for (i, frame) in frames.iter().enumerate() {
                assert_ne!(
                    held_address(*frame),
                    before[i],
                    "the list of frame {i} was moved by the major"
                );
            }
            break stats;
        }
        assert!(pushed < 100_000, "the frames outgrow the last major collection");
    };

    assert_eq!(major.root_frames, pushed as u64, "a major collection walks every frame");
    assert_eq!(major.root_frames_passed_over, 0);
    for (i, frame) in frames.iter().enumerate() {
        assert_eq!(held_head(*frame), i as i64);
    }
}

/// Intent: an oversize frame has a chunk of its own and holds sixty-two lists;
/// it is walked once, the frames around it are walked when they are new, and
/// every list reads as it did.
#[test]
fn an_oversize_frame_and_the_frames_around_it_keep_what_they_hold_across_minor_collections() {
    let mut process = Process::new(Rc::new(RefCell::new(SchemaRegistry::new())));
    let below = push_frame_holding(&mut process, 1);
    let lists: Vec<_> = (0..62).map(|i| int_list(&mut process.heap, 1000 + i)).collect();
    let big = frame_of(&mut process.region, &lists, &[], &[]);
    let above = push_frame_holding(&mut process, 2);
    assert!(
        process.region.chunk_count() >= 3,
        "the oversize frame has a chunk of its own"
    );
    let first = collect_minor(&mut process);
    assert_eq!(first.root_frames, 3);
    collect_major(&mut process);

    let newer = push_frame_holding(&mut process, 3);
    let second = collect_minor(&mut process);

    assert_eq!(second.root_frames, 1);
    let held = |frame: AnyValueRef, slot: usize| {
        let word = unsafe { continuation_word_slot(frame.closure_addr().unwrap(), slot).read() };
        list_head(AnyValueRef::from_raw_word(word).unwrap())
    };
    assert_eq!((held_head(below), held_head(above), held_head(newer)), (1, 2, 3));
    for i in 0..62 {
        assert_eq!(held(big, 1 + i), 1000 + i as i64, "slot {i} of the oversize frame");
    }
}

/// Intent: each collection counts the region's live frames at their bytes as
/// they stand when it runs, however deep the frames go and however many were
/// released since the last collection. Frames allocate nothing on the heap
/// and every frame holds the same list, so between two collections the heap
/// keeps the same bytes and `live_bytes` moves exactly as the frames' bytes do.
#[test]
fn each_collection_counts_the_live_region_bytes_as_they_stand() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::new(schemas);
    let list = int_list(&mut process.heap, 1);
    let mut frames: Vec<*mut u8> = Vec::new();
    let frame_bytes = |frames: &[*mut u8]| -> u64 {
        frames
            .iter()
            .map(|&frame| unsafe { crate::any_value::closure_size(frame) } as u64)
            .sum()
    };
    let push = |process: &mut Process, frames: &mut Vec<*mut u8>, count: usize| {
        for _ in 0..count {
            let outer = frames.last().map_or_else(empty_list_ref, |&frame| frame_ref(frame));
            frames.push(region_frame(process, outer, list));
        }
    };
    push(&mut process, &mut frames, 40_000);
    let first = *process.collect(&mut [] as &mut [AnyValueRef; 0]).stats();
    let mut last = (first.live_bytes, frame_bytes(&frames));
    let mut generations = vec![first.generation];

    let steps = [
        (Some(30_000), 0),
        (Some(25_000), 5_000),
        (Some(1), 0),
        (None, 20_000),
        (Some(12), 3),
    ];
    for (release_to, push_after) in steps {
        if let Some(release_to) = release_to {
            process.region.release(frames[release_to]);
            frames.truncate(release_to);
        }
        push(&mut process, &mut frames, push_after);
        let stats = *process.collect(&mut [] as &mut [AnyValueRef; 0]).stats();
        let now = (stats.live_bytes, frame_bytes(&frames));
        assert_eq!(
            stats.live_bytes as i64 - last.0 as i64,
            now.1 as i64 - last.1 as i64,
            "a {:?} collection's live bytes moved as the frames' bytes did",
            stats.generation
        );
        last = now;
        generations.push(stats.generation);
    }
    assert!(
        generations.contains(&Generation::Minor) && generations.contains(&Generation::Major),
        "the steps reach both kinds of collection: {generations:?}"
    );
}
