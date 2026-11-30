use super::*;
use crate::any_value::AnyValue;
use crate::any_value::{AnyValueRef, ContinuationShape, ValueKind, closure_header_write, continuation_word_slot};
use crate::heap::{Generation, Heap, SIZE_TABLE};
use crate::process::Process;

const WORD: usize = size_of::<u64>();

/// Push a compiled record the way compiled code does: a continuation image
/// of ref words, then stored pairs, then the trailer naming the record's size.
fn push_compiled(stack: &mut HandlerStack, code: u64, refs: &[u64], pairs: &[(u64, ValueKind)]) -> *mut u8 {
    let shape = ContinuationShape {
        words: refs.len() + 2 * pairs.len(),
        refs: refs.len(),
        pairs: pairs.len(),
    };
    let record_bytes = handler_record_bytes(shape.size());
    let image = stack.reserve(record_bytes);
    // SAFETY: `reserve` handed back `record_bytes` bytes for this record alone.
    unsafe {
        closure_header_write(image, shape.header_word(0));
        (image.add(8) as *mut u64).write(code);
        for (at, word) in refs.iter().enumerate() {
            continuation_word_slot(image, at).write(*word);
        }
        for (pair, (word, kind)) in pairs.iter().enumerate() {
            continuation_word_slot(image, refs.len() + 2 * pair).write(*word);
            continuation_word_slot(image, refs.len() + 2 * pair + 1).write(kind.tag() as u64);
        }
        (image.add(record_bytes - WORD) as *mut u64).write(record_bytes as u64);
    }
    image
}

fn code_of(record: Innermost) -> u64 {
    match record {
        // SAFETY: a compiled record is a closure image whose second word is its code.
        Innermost::Compiled(image) => unsafe { (image.add(8) as *const u64).read() },
        Innermost::Interpreter => panic!("expected a compiled record"),
    }
}

#[test]
fn a_raise_reaches_the_innermost_handler_whichever_kind_pushed_it() {
    let mut stack = HandlerStack::default();
    assert_eq!(stack.innermost(), None, "a process outside every try has no handler");

    push_compiled(&mut stack, 0x100, &[], &[(7, ValueKind::INT)]);
    stack.push_interpreter();
    push_compiled(&mut stack, 0x300, &[], &[(1, ValueKind::INT), (2, ValueKind::INT)]);
    assert_eq!(stack.depth(), 3);

    assert_eq!(code_of(stack.innermost().unwrap()), 0x300);
    stack.pop();
    assert_eq!(stack.innermost(), Some(Innermost::Interpreter));
    stack.pop();
    assert_eq!(code_of(stack.innermost().unwrap()), 0x100);
    stack.pop();
    assert_eq!(stack.innermost(), None);
    assert_eq!(stack.depth(), 0);
}

#[test]
fn growing_the_stack_keeps_every_record_intact() {
    let mut stack = HandlerStack::default();
    for code in 0..500u64 {
        push_compiled(&mut stack, code, &[], &[(code * 10, ValueKind::INT)]);
    }
    assert_eq!(stack.depth(), 500);
    for code in (0..500u64).rev() {
        let Some(Innermost::Compiled(image)) = stack.innermost() else {
            panic!("expected a compiled record");
        };
        assert_eq!(code_of(Innermost::Compiled(image)), code);
        // SAFETY: the record is a continuation image with one pair.
        assert_eq!(unsafe { pair_held(image, 0) }, (code * 10, ValueKind::INT));
        stack.pop();
    }
}

/// The pair at word `at` of the continuation image: its word and its kind.
///
/// # Safety
///
/// `image` must be a live continuation holding a pair at `at`.
unsafe fn pair_held(image: *const u8, at: usize) -> (u64, ValueKind) {
    unsafe {
        let kind = continuation_word_slot(image, at + 1).read();
        (
            continuation_word_slot(image, at).read(),
            ValueKind::new(kind as u8).unwrap(),
        )
    }
}

#[test]
fn every_edge_is_handed_to_the_collector_with_its_kind_innermost_first() {
    let mut heap = Heap::new(SIZE_TABLE[0], crate::bits::bits_test::fresh_registry());
    let list = |heap: &mut Heap, n| heap.alloc_list_cons_int(n, AnyValueRef::empty_list()).unwrap();
    let outer = list(&mut heap, 1);
    let inner = list(&mut heap, 2);
    let mut stack = HandlerStack::default();
    push_compiled(&mut stack, 0x1, &[outer.raw_word()], &[(5, ValueKind::INT)]);
    stack.push_interpreter();
    push_compiled(&mut stack, 0x2, &[], &[(inner.raw_word(), inner.tag())]);

    let mut handed = Vec::new();
    stack.for_each_edge(|edge| {
        handed.push(match edge {
            ContinuationEdge::Ref(slot) => (unsafe { *slot }, None),
            ContinuationEdge::Pair(slot, kind) => (unsafe { *slot }, Some(kind)),
        })
    });
    assert_eq!(
        handed,
        vec![
            (inner.raw_word(), Some(inner.tag())),
            (outer.raw_word(), None),
            (5, Some(ValueKind::INT))
        ],
        "innermost first, a ref as a ref and a pair with its kind, and the interpreter's record holds none"
    );

    stack.for_each_edge(|edge| match edge {
        ContinuationEdge::Ref(slot) | ContinuationEdge::Pair(slot, _) => unsafe { *slot += 16 },
    });
    let mut held = Vec::new();
    stack.for_each_edge(|edge| match edge {
        ContinuationEdge::Ref(slot) | ContinuationEdge::Pair(slot, _) => held.push(unsafe { *slot }),
    });
    assert_eq!(held, vec![inner.raw_word() + 16, outer.raw_word() + 16, 21]);
}

/// Push a compiled record copied from the heap continuation `template`: the
/// record compiled code writes for a handler whose image is that continuation.
pub(crate) fn push_template(stack: &mut HandlerStack, template: *const u8) -> *mut u8 {
    // SAFETY: `template` is a live continuation.
    let image_bytes = unsafe { crate::any_value::closure_size(template) };
    let record_bytes = handler_record_bytes(image_bytes);
    let image = stack.reserve(record_bytes);
    // SAFETY: `reserve` handed back `record_bytes` bytes, and `template` spans `image_bytes`.
    unsafe {
        std::ptr::copy_nonoverlapping(template, image, image_bytes);
        (image.add(record_bytes - WORD) as *mut u64).write(record_bytes as u64);
    }
    image
}

/// The destination a record's first capture holds now.
fn destination_held(stack: &HandlerStack) -> crate::heap::FieldDestination {
    let Some(Innermost::Compiled(image)) = stack.innermost() else {
        panic!("a compiled record is innermost");
    };
    let (word, kind) = unsafe { pair_held(image, 0) };
    assert_eq!(kind, ValueKind::DESTINATION);
    crate::heap::FieldDestination::from_word(word)
}

fn heads_from(cell: *mut u8) -> Vec<i64> {
    let mut heads = Vec::new();
    let mut cell = cell as *const crate::any_value::ListCons;
    while !cell.is_null() {
        let cons = unsafe { &*cell };
        let AnyValue::Int(head) = cons.head_value() else {
            panic!("an int head");
        };
        heads.push(head);
        cell = cons.tail_cell_addr() as *const crate::any_value::ListCons;
    }
    heads
}

/// A builder that yields inside a `try` holds its destination in the record's
/// closure image, which only the handler stack's walk reaches. The walk must
/// move the cell and rebase the destination as it does for any closure's
/// captures, and the collection must write its open hole down.
#[test]
fn a_destination_captured_by_a_try_record_follows_its_cell_through_a_minor_and_a_major() {
    let mut process = Process::new(crate::bits::bits_test::fresh_registry());
    let (_, dest) = process.heap.alloc_open_list_cell(AnyValue::int(7));
    push_compiled(
        &mut process.handlers,
        0x1,
        &[],
        &[(dest.word(), ValueKind::DESTINATION)],
    );
    let mut ballast = AnyValueRef::empty_list();
    for n in 0..200 {
        ballast = process.heap.alloc_list_cons_int(n, ballast).unwrap();
    }
    let mut roots = [ballast];

    let minor = process.collect_stats(&mut roots);
    assert_eq!(minor.generation, Generation::Minor);
    assert_eq!(
        minor.open_holes, 1,
        "the record's destination was met and its hole written down"
    );
    let moved = destination_held(&process.handlers);
    assert_ne!(
        moved.cell_addr(),
        dest.cell_addr(),
        "the cell moved and the destination followed"
    );
    assert!(process.heap.destination_is_open(moved));

    let major = process.collect_stats(&mut roots);
    assert_eq!(major.generation, Generation::Major);
    assert_eq!(major.open_holes, 1);
    let rebased = destination_held(&process.handlers);
    assert!(process.heap.destination_is_open(rebased));

    let list = process.heap.alloc_list_cons_int(41, AnyValueRef::empty_list()).unwrap();
    let list = process.heap.alloc_list_cons_int(40, list).unwrap();
    process
        .heap
        .fill_destination(rebased, AnyValue::heap_ptr(list.list_addr().unwrap(), ValueKind::LIST));
    let minor = process.collect_stats(&mut roots);
    assert_eq!(minor.generation, Generation::Minor);
    assert_eq!(minor.open_holes, 0);
    assert_eq!(heads_from(destination_held(&process.handlers).cell_addr()), [7, 40, 41]);
}

/// Compiled code writes a record's first two words with one 16-byte store, so
/// every record, of either kind and of any capture count, starts on a 16-byte
/// boundary, and still does after the stack grows and moves its records.
#[test]
fn every_record_starts_on_a_sixteen_byte_boundary() {
    let mut stack = HandlerStack::default();
    let mut starts = Vec::new();
    for round in 0..40u64 {
        stack.push_interpreter();
        let pairs: Vec<_> = (0..round % 6).map(|value| (value, ValueKind::INT)).collect();
        starts.push(push_compiled(&mut stack, round, &[], &pairs) as usize);
    }
    assert!(
        starts.iter().all(|start| start.is_multiple_of(16)),
        "record starts: {starts:x?}"
    );
    let held: Vec<_> = stack
        .records()
        .filter_map(|(record, _)| match record {
            Innermost::Compiled(image) => Some(image as usize),
            Innermost::Interpreter => None,
        })
        .collect();
    assert_eq!(held.len(), 40);
    assert!(
        held.iter().all(|start| start.is_multiple_of(16)),
        "records after growth: {held:x?}"
    );
}
