//! A collection copies what was allocated since the last one; what an earlier
//! collection kept stays where it is until a major collection.

use super::*;
use crate::any_value::{
    AnyValue, AnyValueRef, EMPTY_LIST, ListCons, ListLink, ListTail, Stored, ValueKind, heap_kind_from_tagged,
    heap_object_word, list_addr_from_tagged,
};
use crate::bits::{BinView, SharedBinHandle, alloc_buffer_view};
use crate::heap::arena::{Age, GRANULE, range, span_len};
use crate::heap::block_pool::{is_pooled_capacity, pick_tip_capacity, pool_alloc, pool_free};
use crate::heap::{StubCounts, StubSite};
use crate::off_heap;
use crate::resource::{ResourceHandle, alloc_resource};
use crate::sync::Ordering;
use std::cell::RefCell;
use std::rc::Rc;

/// A destructor word the test never dispatches: the resource only carries it.
const TEST_DESTRUCTOR: u64 = 0xD7;

fn fresh_registry() -> Rc<RefCell<SchemaRegistry>> {
    Rc::new(RefCell::new(SchemaRegistry::new()))
}

fn cons(heap: &mut Heap, head: i64, tail_bits: u64) -> u64 {
    heap.alloc_list_cons_slot(AnyValue::int(head), tail_bits)
}

fn root_of(bits: u64) -> AnyValueRef {
    let kind = heap_kind_from_tagged(bits).expect("tagged heap root");
    AnyValueRef::from_raw_word(bits)
        .inspect(|root| assert_eq!(root.tag(), kind))
        .expect("heap root ref")
}

/// Collect with `bits` as the only root and return the forwarded bits.
fn collect_list(heap: &mut Heap, bits: u64) -> (u64, GcStats) {
    let mut roots = [root_of(bits)];
    let stats = heap.collect_stats(&mut roots);
    (roots[0].heap_object_word().expect("forwarded list"), stats)
}

#[test]
fn a_heap_that_retains_a_thin_slice_of_what_it_allocates_copies_each_retained_byte_a_bounded_number_of_times() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut retained = EMPTY_LIST;
    let (mut collections, mut copied, mut live) = (0u64, 0u64, 0u64);
    for step in 0..1_000_000i64 {
        if step % 32 == 0 {
            retained = cons(&mut heap, step, retained);
        } else {
            cons(&mut heap, step, EMPTY_LIST);
        }
        if heap.should_gc() {
            let (bits, stats) = collect_list(&mut heap, retained);
            retained = bits;
            collections += 1;
            copied += stats.copied_bytes;
            live = stats.live_bytes;
        }
    }
    assert!(collections >= 100, "the run collects often: {collections}");
    assert!(
        copied <= 4 * live,
        "{collections} collections copied {copied} bytes for {live} live bytes"
    );
}

/// A list of `len` cells, heads counting up from `first`, ending in `tail_bits`.
fn list_of(heap: &mut Heap, first: i64, len: i64, tail_bits: u64) -> u64 {
    (first..first + len).fold(tail_bits, |tail, head| cons(heap, head, tail))
}

/// A list of `len` cells sent from `sender`, as the scheduler sends one: copied
/// through a gift window into a segment, with the bits of the copy's head.
fn gift_of_list(sender: &mut Heap, first: i64, len: i64) -> (GiftSegment, u64) {
    let source = list_of(sender, first, len, EMPTY_LIST);
    let (segment, copied) = crate::sched::gift_copy(sender, &[Stored::of_ref(root_of(source))]);
    (segment, copied[0].heap_ref().heap_object_word().expect("copied list"))
}

fn tail_addr(bits: u64) -> u64 {
    let cell = list_addr_from_tagged(bits).expect("list cell") as *const ListCons;
    unsafe { (*cell).tail_cell_addr() }
}

fn shared_refs(handle: &SharedBinHandle) -> usize {
    unsafe { (*handle.as_raw()).refcount.load(Ordering::Relaxed) }
}

#[test]
fn a_minor_collection_leaves_an_old_object_where_it_is_and_a_major_one_moves_it() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let list = list_of(&mut heap, 0, 8, EMPTY_LIST);
    let (old, stats) = collect_list(&mut heap, list);
    assert_eq!(stats.generation, Generation::Minor, "nothing is old yet");
    assert_ne!(old, list, "the young list was copied into an old block");

    let young = cons(&mut heap, 99, old);
    let (young, stats) = collect_list(&mut heap, young);
    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(stats.copied_bytes, 16, "only the young cell was copied");
    assert_eq!(
        tail_addr(young),
        list_addr_from_tagged(old).unwrap() as u64,
        "the old list did not move"
    );

    let more = list_of(&mut heap, 100, 200, young);
    let (more, stats) = collect_list(&mut heap, more);
    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(stats.live_bytes, (8 + 1 + 200) * 16);

    let (_, stats) = collect_list(&mut heap, more);
    assert_eq!(
        stats.generation,
        Generation::Major,
        "the old bytes outgrew what the last major kept"
    );
    assert_eq!(
        stats.copied_bytes,
        (8 + 1 + 200) * 16,
        "a major collection copies every live object"
    );
}

#[test]
fn old_data_that_died_is_reclaimed_by_the_next_major_collection_and_not_before() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let doomed = list_of(&mut heap, 0, 400, EMPTY_LIST);
    let (doomed, stats) = collect_list(&mut heap, doomed);
    assert_eq!(stats.generation, Generation::Minor);
    let (_, stats) = collect_list(&mut heap, doomed);
    assert_eq!(
        stats.generation,
        Generation::Major,
        "6400 old bytes against a floor of 512"
    );
    assert_eq!(heap.old_after_last_major, 400 * 16);

    let kept = list_of(&mut heap, 0, 100, EMPTY_LIST);
    let (kept, stats) = collect_list(&mut heap, kept);
    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(stats.live_bytes, (400 + 100) * 16, "the dead old list is still held");

    let kept = list_of(&mut heap, 100, 400, kept);
    let (kept, stats) = collect_list(&mut heap, kept);
    assert_eq!(
        stats.generation,
        Generation::Minor,
        "800 of 1,600 live bytes is not past twice 6,400"
    );
    assert_eq!(stats.live_bytes, (400 + 100 + 400) * 16);

    let (_, stats) = collect_list(&mut heap, kept);
    assert_eq!(
        stats.generation,
        Generation::Major,
        "old bytes passed twice what the last major kept"
    );
    assert_eq!(stats.live_bytes, (100 + 400) * 16, "the dead old list was reclaimed");
    assert_eq!(heap.live_baseline, 500 * 16);
    assert_eq!(heap.old_after_last_major, 500 * 16);
}

/// A BinRef is found dead by the collection that examines its chain: a
/// young one by the minor collection, an old one only by a major collection.
#[test]
fn an_old_binref_that_died_is_released_by_a_major_collection_and_a_young_one_by_a_minor() {
    let old_witness = SharedBinHandle::from_bytes(&[1; 8]);
    let young_witness = SharedBinHandle::from_bytes(&[2; 8]);
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let old = alloc_buffer_view(
        &mut heap,
        old_witness.clone(),
        old_witness.bytes_len() as u64 * 8,
        StubSite::FilledBuffer,
    );
    let mut roots = [root_of(heap_object_word(old.as_raw(), ValueKind::BINVIEW))];
    assert_eq!(heap.collect_stats(&mut roots).generation, Generation::Minor);
    assert_ne!(heap.off_heap_old_head, 0, "the survivor is on the old chain");
    assert_eq!(heap.off_heap_head, 0);

    alloc_buffer_view(
        &mut heap,
        young_witness.clone(),
        young_witness.bytes_len() as u64 * 8,
        StubSite::FilledBuffer,
    );
    assert_eq!(shared_refs(&young_witness), 2);
    let stats = heap.collect_stats(&mut []);
    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(
        shared_refs(&young_witness),
        1,
        "the minor sweep released the young stub"
    );
    assert_eq!(
        shared_refs(&old_witness),
        2,
        "the old stub is not examined by a minor sweep"
    );

    let retained = list_of(&mut heap, 0, 100, EMPTY_LIST);
    let (retained, stats) = collect_list(&mut heap, retained);
    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(shared_refs(&old_witness), 2);

    let (_, stats) = collect_list(&mut heap, retained);
    assert_eq!(stats.generation, Generation::Major);
    assert_eq!(shared_refs(&old_witness), 1, "the major sweep released the old stub");
    assert_eq!((heap.off_heap_head, heap.off_heap_old_head), (0, 0));
}

/// Dropping the heap releases the stubs of both chains.
#[test]
fn dropping_a_heap_releases_its_young_and_its_old_stubs() {
    let witnesses = [SharedBinHandle::from_bytes(&[1]), SharedBinHandle::from_bytes(&[2])];
    {
        let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
        let old = alloc_buffer_view(
            &mut heap,
            witnesses[0].clone(),
            witnesses[0].bytes_len() as u64 * 8,
            StubSite::FilledBuffer,
        );
        let mut roots = [root_of(heap_object_word(old.as_raw(), ValueKind::BINVIEW))];
        heap.collect_stats(&mut roots);
        alloc_buffer_view(
            &mut heap,
            witnesses[1].clone(),
            witnesses[1].bytes_len() as u64 * 8,
            StubSite::FilledBuffer,
        );
        assert_eq!(witnesses.each_ref().map(shared_refs), [2, 2]);
    }
    assert_eq!(witnesses.each_ref().map(shared_refs), [1, 1]);
}

#[test]
fn a_grafted_gift_is_young_so_a_minor_collection_copies_it_and_what_points_at_it_stays_valid() {
    let reg = fresh_registry();
    let mut sender = Heap::new(SIZE_TABLE[0], reg.clone());
    let mut receiver = Heap::new(SIZE_TABLE[0], reg);
    let (segment, gift) = gift_of_list(&mut sender, 1, 3);
    receiver.graft(segment);
    assert_eq!(receiver.live_baseline, 0, "the gift is young bytes, not old");

    let above = cons(&mut receiver, 0, gift);
    let (above, stats) = collect_list(&mut receiver, above);

    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(
        stats.copied_bytes,
        4 * 16,
        "the receiver's cell and the gift's three were copied"
    );
    assert_eq!(stats.live_bytes, 4 * 16);
    assert_ne!(
        tail_addr(above),
        list_addr_from_tagged(gift).unwrap() as u64,
        "the gift's cells moved out of its block"
    );
    let mut sum = 0;
    let mut cursor = root_of(above);
    while !cursor.is_empty_list() {
        sum += match list_head_stored(cursor).expect("head") {
            head if head.kind == u64::from(ValueKind::INT.tag()) => head.word as i64,
            other => panic!("an int head, found {other:?}"),
        };
        cursor = list_tail_stored(cursor).expect("tail").heap_ref();
    }
    assert_eq!(sum, 1 + 2 + 3);
}

/// A gift's cells are shared from birth: they refuse an in-place rewrite as a
/// kept cell does, so a rebuilt cell is always a fresh one.
#[test]
fn a_grafted_list_cell_is_not_rewritten_in_place() {
    let reg = fresh_registry();
    let mut sender = Heap::new(SIZE_TABLE[0], reg.clone());
    let mut receiver = Heap::new(SIZE_TABLE[0], reg);
    let (segment, gift) = gift_of_list(&mut sender, 1, 2);
    receiver.graft(segment);
    let young = cons(&mut receiver, 7, EMPTY_LIST);

    let rebuilt = receiver
        .reuse_or_alloc_list_cons_raw_kind(
            root_of(gift),
            5,
            ValueKind::INT,
            AnyValue::from_ref(root_of(young)).expect("young list"),
            true,
        )
        .expect("rebuild");

    assert_ne!(rebuilt, root_of(gift), "a fresh cell was allocated");
    assert_ne!(tail_addr(gift), list_addr_from_tagged(young).unwrap() as u64);
}

fn alloc_unrooted_stubs(heap: &mut Heap, binaries: usize, resources: usize) {
    for _ in 0..binaries {
        alloc_buffer_view(heap, SharedBinHandle::from_bytes(&[7; 8]), 64, StubSite::FilledBuffer);
    }
    for _ in 0..resources {
        let handle = ResourceHandle::new(1, TEST_DESTRUCTOR);
        alloc_resource(heap, handle);
    }
}

/// A collection decides each binary stub in one walk: a heap of binary stubs
/// and no resources follows one chain link per stub, whether the stubs die or
/// survive.
#[test]
fn a_collection_follows_one_link_per_binary_stub() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    alloc_unrooted_stubs(&mut heap, 5, 0);
    assert_eq!(heap.collect_stats(&mut []).stub_visits, 5, "dead stubs");

    let survivors: Vec<AnyValueRef> = (0..5)
        .map(|_| {
            let pb = alloc_buffer_view(
                &mut heap,
                SharedBinHandle::from_bytes(&[7; 8]),
                64,
                StubSite::FilledBuffer,
            );
            root_of(heap_object_word(pb.as_raw(), ValueKind::BINVIEW))
        })
        .collect();
    let mut roots = survivors;
    assert_eq!(heap.collect_stats(&mut roots).stub_visits, 5, "surviving stubs");
}

/// A collection decides every stub, binary or resource, in one walk, so a
/// heap of N binary stubs and R resource stubs follows N + R chain links: no
/// separate search precedes the sweep.
#[test]
fn a_collection_walks_the_binary_and_resource_stubs_once_each() {
    let (binaries, resources) = (4, 3);
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    alloc_unrooted_stubs(&mut heap, binaries, resources);

    let mut sweep_visits = 0;
    off_heap::sweep(
        &mut heap,
        Generation::Minor,
        &mut sweep_visits,
        &mut StubCounts::default(),
    );
    assert_eq!(sweep_visits, (binaries + resources) as u64);
    assert_eq!(
        heap.pending_dtors.len(),
        resources,
        "every dead unclaimed resource queued its destructor"
    );

    alloc_unrooted_stubs(&mut heap, binaries, resources);
    assert_eq!(heap.collect_stats(&mut []).stub_visits, (binaries + resources) as u64);
}

/// One chain holds both kinds, interleaved as they were allocated, and one
/// sweep decides each: a dead BinRef releases its buffer, a dead unclaimed
/// resource queues (destructor, payload) newest first, and each survivor is
/// relinked onto the old chain in its own kind.
#[test]
fn one_sweep_decides_interleaved_binrefs_and_resources() {
    let buffers = [
        SharedBinHandle::from_bytes(&[1; 8]),
        SharedBinHandle::from_bytes(&[2; 8]),
        SharedBinHandle::from_bytes(&[3; 8]),
    ];
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut views = Vec::new();
    let mut resources = Vec::new();
    for (payload, buffer) in (1u64..).zip(&buffers) {
        views.push(alloc_buffer_view(&mut heap, buffer.clone(), 64, StubSite::FilledBuffer));
        resources.push(alloc_resource(&mut heap, ResourceHandle::new(payload, TEST_DESTRUCTOR)));
    }
    let mut roots = [
        root_of(heap_object_word(views[1].as_raw(), ValueKind::BINVIEW)),
        root_of(heap_object_word(resources[1].as_raw(), ValueKind::RESOURCE)),
    ];

    let stats = heap.collect_stats(&mut roots);

    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(stats.stub_visits, 6, "one visit per off-heap object");
    let released = |buffer: &SharedBinHandle| unsafe { (*buffer.as_raw()).refcount.load(Ordering::Relaxed) };
    assert_eq!(
        [&buffers[0], &buffers[1], &buffers[2]].map(released),
        [1, 2, 1],
        "only the live buffer keeps the heap's reference"
    );
    assert_eq!(
        heap.pending_dtors,
        [(TEST_DESTRUCTOR, 3), (TEST_DESTRUCTOR, 1)],
        "the dead resources queued, newest first; the live one did not"
    );
    let old = heap.off_heap_old_head;
    assert_eq!(heap_kind_from_tagged(old), Some(ValueKind::BINREF));
    let binref = unsafe { crate::bits::BinRef::from_raw(crate::any_value::heap_word_addr(old)) };
    assert_eq!(heap_kind_from_tagged(binref.off_heap_next()), Some(ValueKind::RESOURCE));
    assert_eq!(
        unsafe { crate::resource::ResourceStub::from_raw(crate::any_value::heap_word_addr(binref.off_heap_next())) }
            .off_heap_next(),
        0,
        "the survivors are the whole old chain"
    );
    assert_eq!(heap.off_heap_head, 0);
}

/// A minor collection follows only the young chain; a major collection also
/// follows the old chain, where both kinds of survivor sit.
#[test]
fn a_major_collection_follows_the_old_chain_and_a_minor_does_not() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let pb = alloc_buffer_view(
        &mut heap,
        SharedBinHandle::from_bytes(&[7; 8]),
        64,
        StubSite::FilledBuffer,
    );
    let rs = alloc_resource(&mut heap, ResourceHandle::new(1, TEST_DESTRUCTOR));
    let ballast = list_of(&mut heap, 0, 400, EMPTY_LIST);
    let mut roots = [
        root_of(heap_object_word(pb.as_raw(), ValueKind::BINVIEW)),
        root_of(heap_object_word(rs.as_raw(), ValueKind::RESOURCE)),
        root_of(ballast),
    ];
    let first = heap.collect_stats(&mut roots);
    assert_eq!(first.generation, Generation::Minor);
    assert_eq!(first.stub_visits, 2, "one sweep link per stub");
    assert_ne!(heap.off_heap_old_head, 0, "both survivors are on the one old chain");
    assert_eq!(heap.off_heap_head, 0);

    let second = heap.collect_stats(&mut roots);
    assert_eq!(second.generation, Generation::Major);
    assert_eq!(second.stub_visits, 2, "the major collection follows the old chain");
    assert_ne!(heap.off_heap_old_head, 0);
}

/// A minor collection looks inside every young object, so a write into one is
/// safe wherever it sits: in the tip, or in the block a huge object is parked
/// alone in. Only the tip is the range `[block_start, bump_top)` that compiled
/// code can test inline.
#[test]
fn a_huge_object_parked_alone_is_young_though_it_lies_outside_the_tip() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let small = heap.alloc(16);
    let huge = heap.alloc(1 << 20);

    assert!(range().is_young(small));
    assert!(range().is_young(huge), "a parked block is young");
    let in_tip = |p: *mut u8| heap.block_start <= p && p < heap.tip.top;
    assert!(in_tip(small));
    assert!(!in_tip(huge), "the huge object does not move the tip");
}

fn counts(pairs: &[(StubSite, u64)]) -> StubCounts {
    let mut counts = StubCounts::default();
    for &(site, n) in pairs {
        for _ in 0..n {
            counts.record(site);
        }
    }
    counts
}

/// `left` followed by `right`, through the one append.
fn append_bytes(heap: &mut Heap, left: &[u8], view: Option<BinView>, right: &[u8]) -> AnyValue {
    unsafe {
        heap.alloc_concatenation(left, view, right.len(), |dest| {
            dest.write_copy_of_slice(right);
        })
    }
}

fn bytes_of(value: AnyValue) -> (BinView, Vec<u8>) {
    let stub = unsafe { BinView::from_raw(value.heap_addr().expect("a stub")) };
    let bytes = unsafe { std::slice::from_raw_parts(stub.bytes_ptr(), stub.bytes_len()) }.to_vec();
    (stub, bytes)
}

/// Every place that makes a binary view is counted under its own site by the
/// heap that made it, and so is every BinRef; a minor collection reports which
/// BinRefs it kept. Each site is driven once through the call that production
/// code uses. A window and an in-place append make a view and no BinRef.
#[test]
fn a_minor_collection_counts_the_views_and_binrefs_each_site_made_and_the_binrefs_it_kept() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let big = vec![1u8; SHARED_BIN_THRESHOLD_BYTES + 1];

    let filled = heap.alloc_bitstring(&big, big.len() as u64 * 8);
    let grown = append_bytes(&mut heap, &big, None, &[2]);
    let (grown_stub, grown_bytes) = bytes_of(grown);
    let appended = append_bytes(&mut heap, &grown_bytes, Some(grown_stub), &[3]);
    let window = unsafe { heap.slice(word_of(grown_stub), 8, big.len() as u64 * 8) };

    let mut roots = [filled, appended, window].map(AnyValue::ref_word);
    let stats = heap.collect_stats(&mut roots);

    assert_eq!(
        stats.stubs_made,
        counts(&[
            (StubSite::FilledBuffer, 1),
            (StubSite::GrownBuffer, 1),
            (StubSite::AppendedInPlace, 1),
            (StubSite::WindowOfBuffer, 1),
        ]),
        "each call made one view under its own site"
    );
    assert_eq!(
        stats.binrefs_made,
        counts(&[(StubSite::FilledBuffer, 1), (StubSite::GrownBuffer, 1)]),
        "only the calls that brought a buffer into the heap made a BinRef"
    );
    assert_eq!(
        stats.stubs_survived,
        counts(&[(StubSite::FilledBuffer, 1), (StubSite::GrownBuffer, 1)]),
        "the grown buffer's own view died, but the appended view and the window kept its BinRef"
    );
    assert_eq!(stats.stub_visits, 2, "one visit per BinRef, however many views name it");

    let again = heap.collect_stats(&mut roots);
    assert_eq!(
        (again.stubs_made, again.binrefs_made),
        (StubCounts::default(), StubCounts::default()),
        "made counts restart at each collection"
    );
    assert_eq!(
        again.stubs_survived,
        StubCounts::default(),
        "a minor collection does not examine old BinRefs"
    );
}

/// A major collection examines the old BinRefs too, so it counts the survivors
/// among BinRefs earlier collections kept, under the site that made them.
#[test]
fn a_major_collection_counts_old_survivors_under_their_original_site() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let big = vec![1u8; SHARED_BIN_THRESHOLD_BYTES + 1];
    let filled = heap.alloc_bitstring(&big, big.len() as u64 * 8);
    let ballast = list_of(&mut heap, 0, 400, EMPTY_LIST);
    let mut roots = [filled.ref_word(), root_of(ballast)];
    assert_eq!(heap.collect_stats(&mut roots).generation, Generation::Minor);

    let major = heap.collect_stats(&mut roots);
    assert_eq!(major.generation, Generation::Major);
    assert_eq!(major.stubs_made, StubCounts::default());
    assert_eq!(major.stubs_survived, counts(&[(StubSite::FilledBuffer, 1)]));
}

/// A message copy makes the receiver's view and BinRef under its own site.
#[test]
fn a_message_copy_counts_as_its_own_site_on_the_receiving_heap() {
    let mut sender = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut receiver = Heap::new(SIZE_TABLE[0], fresh_registry());
    let big = vec![1u8; SHARED_BIN_THRESHOLD_BYTES + 1];
    let filled = sender.alloc_bitstring(&big, big.len() as u64 * 8);
    let copy = deep_copy_any_value(filled, &sender.view(), &mut receiver);

    let stats = receiver.collect_stats(&mut [copy.ref_word()]);
    assert_eq!(stats.stubs_made, counts(&[(StubSite::MessageCopy, 1)]));
    assert_eq!(stats.binrefs_made, counts(&[(StubSite::MessageCopy, 1)]));
    assert_eq!(stats.stubs_survived, counts(&[(StubSite::MessageCopy, 1)]));
}

/// A buffer of `len` bytes in `heap` and a witness holding a reference to it, so
/// a test can read how many references the buffer has.
fn witnessed_buffer(heap: &mut Heap, bytes: &[u8]) -> (AnyValue, SharedBinHandle) {
    let value = heap.alloc_bitstring(bytes, bytes.len() as u64 * 8);
    let witness = unsafe { SharedBinHandle::retain_from_raw(view_of(value).shared_raw()) };
    (value, witness)
}

/// The tagged word that names `view`.
fn word_of(view: BinView) -> u64 {
    AnyValue::heap_ptr(view.as_raw(), ValueKind::BINVIEW)
        .ref_word()
        .raw_word()
}

fn view_of(value: AnyValue) -> BinView {
    unsafe { BinView::from_raw(value.heap_addr().expect("a view")) }
}

/// The view a collection left in `root`.
fn view_in(root: AnyValueRef) -> BinView {
    view_of(AnyValue::from_ref(root).expect("a heap root"))
}

fn view_bytes(view: BinView) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(view.bytes_ptr(), view.bytes_len()) }.to_vec()
}

/// Windows of a buffer take no reference of their own: the heap holds one
/// reference through the buffer's BinRef, and it stays while any view of the
/// buffer lives, whichever view that is. When the last view dies the sweep that
/// finds the BinRef unreached releases the reference.
#[test]
fn a_binref_outlives_its_buffers_own_view_and_dies_with_its_last_window() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let (whole, witness) = witnessed_buffer(&mut heap, &[9u8; 200]);
    let window = unsafe { heap.slice(word_of(view_of(whole)), 80, 800) };
    assert_eq!(window.kind(), ValueKind::BINVIEW);
    assert_eq!(
        shared_refs(&witness),
        2,
        "a window retains nothing: the witness and the BinRef"
    );
    let retained = list_of(&mut heap, 0, 100, EMPTY_LIST);

    let mut roots = [window.ref_word(), root_of(retained)];
    let first = heap.collect_stats(&mut roots);
    assert_eq!(first.generation, Generation::Minor);
    assert_eq!(first.stub_visits, 1, "one BinRef visited for two views");
    assert_eq!(first.stubs_survived, counts(&[(StubSite::FilledBuffer, 1)]));
    assert_eq!(
        shared_refs(&witness),
        2,
        "the window kept the BinRef after the whole view died"
    );

    roots[0] = AnyValueRef::empty_list();
    let second = heap.collect_stats(&mut roots);
    assert_eq!(second.generation, Generation::Major);
    assert_eq!(second.stub_visits, 1);
    assert_eq!(second.stubs_survived, StubCounts::default());
    assert_eq!(
        shared_refs(&witness),
        1,
        "no view names the BinRef, so the major released it"
    );
    assert_eq!(heap.off_heap_old_head, 0);
}

/// A view made after a collection can name a BinRef that collection kept. A
/// minor collection leaves that BinRef where it is, does not visit it, and the
/// young view still reads the buffer; a major collection then copies it and
/// keeps it because the view names it.
#[test]
fn a_young_view_of_an_old_binref_survives_a_minor_and_a_major_collection() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let bytes: Vec<u8> = (0..200u8).collect();
    let (whole, witness) = witnessed_buffer(&mut heap, &bytes);
    let mut roots = [whole.ref_word()];
    assert_eq!(heap.collect_stats(&mut roots).generation, Generation::Minor);
    let old_whole = view_in(roots[0]);
    let old_binref = old_whole.binref().as_raw();
    assert!(!range().is_young(old_binref), "the buffer's BinRef is old");

    let window = unsafe { heap.slice(word_of(old_whole), 560, 800) };
    assert!(range().is_young(view_of(window).as_raw()));
    assert_eq!(
        view_of(window).binref().as_raw(),
        old_binref,
        "the window names the old BinRef"
    );
    roots = [window.ref_word()];
    let minor = heap.collect_stats(&mut roots);
    assert_eq!(minor.generation, Generation::Minor);
    assert_eq!(minor.stub_visits, 0, "a minor collection does not visit an old BinRef");
    let kept = view_in(roots[0]);
    assert_eq!(kept.binref().as_raw(), old_binref, "the BinRef stayed where it was");
    assert_eq!(view_bytes(kept), &bytes[70..170]);
    assert_eq!(shared_refs(&witness), 2);

    let retained = list_of(&mut heap, 0, 100, EMPTY_LIST);
    let mut roots = [roots[0], root_of(retained)];
    assert_eq!(heap.collect_stats(&mut roots).generation, Generation::Minor);
    let major = heap.collect_stats(&mut roots);
    assert_eq!(major.generation, Generation::Major);
    assert_eq!(major.stub_visits, 1);
    assert_eq!(major.stubs_survived, counts(&[(StubSite::FilledBuffer, 1)]));
    let moved = view_in(roots[0]);
    assert_ne!(
        moved.binref().as_raw(),
        old_binref,
        "the major collection moved the BinRef"
    );
    assert_eq!(view_bytes(moved), &bytes[70..170]);
    assert_eq!(
        shared_refs(&witness),
        2,
        "the window kept the one BinRef through the major"
    );
    drop(heap);
    assert_eq!(shared_refs(&witness), 1);
}

/// A send gives the receiver its own BinRef over the one buffer: the buffer's
/// reference count rises by one, the two heaps name different BinRefs, and each
/// heap releases exactly its own reference when it goes.
#[test]
fn a_send_gives_the_receiver_its_own_binref_and_both_heaps_release() {
    let mut sender = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut receiver = Heap::new(SIZE_TABLE[0], fresh_registry());
    let bytes: Vec<u8> = (0..200u8).collect();
    let (whole, witness) = witnessed_buffer(&mut sender, &bytes);
    assert_eq!(shared_refs(&witness), 2);

    let copy = deep_copy_any_value(whole, &sender.view(), &mut receiver);
    assert_eq!(
        shared_refs(&witness),
        3,
        "the receiver's BinRef holds its own reference"
    );
    let (sent, received) = (view_of(whole), view_of(copy));
    assert_ne!(sent.binref().as_raw(), received.binref().as_raw());
    assert_eq!(sent.shared_raw(), received.shared_raw());
    assert_eq!(view_bytes(received), bytes);
    assert_eq!(receiver.off_heap_head, received.binref().word());
    assert_eq!(sender.off_heap_head, sent.binref().word());

    drop(sender);
    assert_eq!(shared_refs(&witness), 2, "the sender released its BinRef");
    assert_eq!(view_bytes(received), bytes);
    drop(receiver);
    assert_eq!(shared_refs(&witness), 1);
}

/// Collect `root` with a minor collection, then with a major one: the minor
/// promotes a retained list beside it, and the next collection is major.
fn collect_through_a_major(heap: &mut Heap, root: &mut AnyValueRef) {
    assert_eq!(
        heap.collect_stats(std::slice::from_mut(root)).generation,
        Generation::Minor
    );
    let retained = list_of(heap, 0, 100, EMPTY_LIST);
    let mut roots = [*root, root_of(retained)];
    assert_eq!(heap.collect_stats(&mut roots).generation, Generation::Minor);
    assert_eq!(heap.collect_stats(&mut roots).generation, Generation::Major);
    *root = roots[0];
}

fn small_bitstring_is_shared(root: AnyValueRef) -> bool {
    unsafe { crate::any_value::bitstring_is_shared(root.bitstring_addr().expect("a small bitstring")) }
}

fn small_bitstring_bytes(root: AnyValueRef) -> Vec<u8> {
    let addr = root.bitstring_addr().expect("a small bitstring");
    let len = (unsafe { crate::any_value::bitstring_bit_len(addr) } as usize).div_ceil(8);
    unsafe { std::slice::from_raw_parts(crate::any_value::bitstring_bytes_ptr(addr), len) }.to_vec()
}

/// A small bitstring is born unshared. Sharing it sets the mark in its first
/// word, above the length, so the length still reads as before, and the
/// collector carries the mark through a minor and a major collection.
#[test]
fn a_small_bitstrings_shared_mark_leaves_its_length_and_survives_collection() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let small = heap.alloc_bitstring(b"abc", 24);
    let mut roots = [small.ref_word()];
    assert!(!small_bitstring_is_shared(roots[0]), "a new bitstring has one holder");

    heap.mark_published_ref_aliased(roots[0]).expect("share");
    heap.mark_published_ref_aliased(roots[0]).expect("share again");
    assert!(small_bitstring_is_shared(roots[0]));
    assert_eq!(
        heap.binaries_shared(),
        1,
        "a binary is counted once, when its mark is set"
    );
    assert_eq!(
        small_bitstring_bytes(roots[0]),
        b"abc",
        "the mark is not part of the length"
    );

    collect_through_a_major(&mut heap, &mut roots[0]);
    assert!(small_bitstring_is_shared(roots[0]), "collection keeps the mark");
    assert_eq!(small_bitstring_bytes(roots[0]), b"abc");
}

/// A view's mark sits in the word that points at its BinRef. The collector
/// rewrites that pointer when it moves the BinRef, and keeps the mark; the
/// BinRef still reads without it.
#[test]
fn a_views_shared_mark_survives_the_collectors_rewrite_of_its_binref_word() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let bytes: Vec<u8> = (0..200u8).collect();
    let (whole, _witness) = witnessed_buffer(&mut heap, &bytes);
    assert!(!view_of(whole).is_shared(), "a filled buffer's view has one holder");
    let mut roots = [whole.ref_word()];
    heap.mark_published_ref_aliased(roots[0]).expect("share");
    assert!(view_in(roots[0]).is_shared());
    let before = view_in(roots[0]).binref().as_raw();

    collect_through_a_major(&mut heap, &mut roots[0]);
    let moved = view_in(roots[0]);
    assert_ne!(
        moved.binref().as_raw(),
        before,
        "the major moved the BinRef and rewrote the view"
    );
    assert!(moved.is_shared(), "the rewrite keeps the mark");
    assert_eq!(view_bytes(moved), bytes);
}

/// A slice does not own the room after its buffer's bytes, so it is born
/// shared, and it marks its source: two views now reach the same bytes.
#[test]
fn a_slice_is_born_shared_and_marks_its_source() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let bytes: Vec<u8> = (0..200u8).collect();
    let (whole, _witness) = witnessed_buffer(&mut heap, &bytes);
    let window = unsafe { heap.slice(word_of(view_of(whole)), 560, 800) };
    assert!(view_of(window).is_shared());
    assert!(view_of(whole).is_shared());
    assert_eq!(
        heap.binaries_shared(),
        1,
        "the source is marked; the slice is born marked"
    );
}

/// An append that writes into its left view's buffer leaves that view short
/// of the buffer's end, so the view is marked; the longer view it makes is
/// the one view that reaches the end, and is born clear.
#[test]
fn an_append_in_place_marks_the_view_it_grew_from_and_not_the_new_one() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let left: Vec<u8> = (0..100u8).collect();
    let grown = append_bytes(&mut heap, &left, None, &[1; 100]);
    let grown_bytes = view_bytes(view_of(grown));
    let longer = append_bytes(&mut heap, &grown_bytes, Some(view_of(grown)), b"x");
    assert_eq!(
        view_of(longer).shared_raw(),
        view_of(grown).shared_raw(),
        "the append wrote into the left's buffer"
    );
    assert!(view_of(grown).is_shared());
    assert!(!view_of(longer).is_shared());
}

/// A copy into another process: a view's copy names a frozen buffer the
/// sender also reaches, so it is born shared; a small bitstring's copy is a
/// new object only the receiver holds, so it is born clear.
#[test]
fn a_copied_view_is_shared_and_a_copied_small_bitstring_is_not() {
    let mut sender = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut receiver = Heap::new(SIZE_TABLE[0], fresh_registry());
    let bytes: Vec<u8> = (0..200u8).collect();
    let (whole, _witness) = witnessed_buffer(&mut sender, &bytes);
    let small = sender.alloc_bitstring(b"abc", 24);
    sender.mark_published_ref_aliased(small.ref_word()).expect("share");

    let view_copy = deep_copy_any_value(whole, &sender.view(), &mut receiver);
    let small_copy = deep_copy_any_value(small, &sender.view(), &mut receiver);
    assert!(view_of(view_copy).is_shared());
    assert!(!small_bitstring_is_shared(small_copy.ref_word()));
    assert_eq!(small_bitstring_bytes(small_copy.ref_word()), b"abc");
}

fn young_granules(block: &Block) -> Vec<bool> {
    (0..span_len(block.capacity))
        .step_by(GRANULE)
        .map(|offset| range().is_young(unsafe { block.start.add(offset) }))
        .collect()
}

fn every_granule_is_young(blocks: &[Block]) -> bool {
    blocks
        .iter()
        .all(|block| young_granules(block).iter().all(|&young| young))
}

fn no_granule_is_young(blocks: &[Block]) -> bool {
    blocks
        .iter()
        .all(|block| young_granules(block).iter().all(|&young| !young))
}

#[test]
fn allocation_makes_blocks_young_and_a_collection_makes_what_it_keeps_old() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let list = list_of(&mut heap, 0, 400, EMPTY_LIST);
    let young: Vec<Block> = std::iter::once(heap.current_block())
        .chain(heap.young_blocks.iter().copied())
        .collect();
    assert!(young.len() > 1, "the tip climbed, so there are parked blocks too");
    assert!(
        every_granule_is_young(&young),
        "the tip and every parked block are young"
    );

    collect_list(&mut heap, list);
    assert!(heap.old_blocks.len() > 1, "the copy overflowed its first block");
    assert!(
        no_granule_is_young(&heap.old_blocks),
        "to-space and its overflow are old from birth, and never marked young"
    );
    assert!(
        every_granule_is_young(&[heap.current_block()]),
        "allocation continues in a young tip"
    );
}

#[test]
fn a_huge_object_a_collection_copies_is_old_and_one_allocation_makes_is_young() {
    let reg = fresh_registry();
    let tuple = reg.borrow_mut().register(Schema::tuple_of_arity(200));
    let mut heap = Heap::new(SIZE_TABLE[0], reg);
    let big = heap.alloc_struct(tuple);
    assert!(range().is_young(big), "a huge object is parked young");
    assert!(range().is_young(big));

    let mut roots = [AnyValueRef::from_heap_object(ValueKind::STRUCT, big).expect("struct ref")];
    heap.collect_stats(&mut roots);
    let moved = roots[0].struct_addr().expect("struct");
    assert_ne!(moved, big);
    assert!(
        !range().is_young(moved),
        "the collector's copy of a huge object is parked old"
    );
    assert!(!range().is_young(moved));
}

#[test]
fn a_grafted_gift_block_is_young_and_a_collection_that_copies_it_releases_it() {
    let reg = fresh_registry();
    let mut sender = Heap::new(SIZE_TABLE[0], reg.clone());
    let mut receiver = Heap::new(SIZE_TABLE[0], reg);
    let (segment, gift) = gift_of_list(&mut sender, 1, 3);
    assert!(
        range().is_young(list_addr_from_tagged(gift).unwrap()),
        "a gift's block is young while it is a segment"
    );
    receiver.graft(segment);
    let grafted = *receiver.young_blocks.last().expect("grafted block");
    assert!(every_granule_is_young(&[grafted]), "and when it is grafted");

    let root = cons(&mut receiver, 0, gift);
    collect_list(&mut receiver, root);
    let released_to_the_pool_and_taken_as_the_new_tip = receiver.current_block().start == grafted.start;
    if released_to_the_pool_and_taken_as_the_new_tip {
        assert!(every_granule_is_young(&[receiver.current_block()]));
    } else {
        let held = receiver
            .old_blocks
            .iter()
            .chain(receiver.young_blocks.iter())
            .any(|block| block.start == grafted.start);
        assert!(!held, "the collection released the grafted block");
    }
}

#[test]
fn dropping_a_heap_leaves_none_of_its_blocks_young() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let list = list_of(&mut heap, 0, 300, EMPTY_LIST);
    collect_list(&mut heap, list);
    list_of(&mut heap, 0, 300, EMPTY_LIST);
    let blocks: Vec<Block> = heap
        .old_blocks
        .iter()
        .chain(heap.young_blocks.iter())
        .copied()
        .chain(std::iter::once(heap.current_block()))
        .collect();
    assert!(
        !heap.old_blocks.is_empty(),
        "the heap holds old blocks before it is dropped"
    );
    assert!(
        blocks.iter().any(|block| young_granules(block).contains(&true)),
        "and young ones"
    );
    drop(heap);
    assert_released_blocks_read_clean_when_made_old(&blocks);
}

/// Every block of a dropped heap is back in the pool, and made old again it
/// reads not young whatever its last life left under it. A pooled block keeps
/// its table bytes when it is released; nothing asks the age of a free block.
fn assert_released_blocks_read_clean_when_made_old(blocks: &[Block]) {
    for block in blocks {
        if !is_pooled_capacity(block.capacity) {
            assert!(
                no_granule_is_young(&[*block]),
                "an exact block's release clears its span"
            );
            continue;
        }
        let mut taken = Vec::new();
        loop {
            let q = pool_alloc(block.capacity, Age::Old);
            taken.push(q);
            if q == block.start {
                break;
            }
            assert!(taken.len() <= blocks.len() + 64, "the block was not found in the pool");
        }
        assert!(
            no_granule_is_young(&[*block]),
            "made old, the released block is not young"
        );
        for q in taken {
            pool_free(q, block.capacity);
        }
    }
}

/// The cell `bits` names.
fn cell_of(bits: u64) -> &'static ListCons {
    unsafe { &*(list_addr_from_tagged(bits).expect("list cell") as *const ListCons) }
}

/// A cell whose link is a hole: a terminator flag with no cell behind it.
fn hole_cell(heap: &mut Heap, head: i64) -> u64 {
    let bits = cons(heap, head, EMPTY_LIST);
    let cell = list_addr_from_tagged(bits).expect("list cell") as *mut ListCons;
    unsafe { *cell = ListCons::with_link(head as u64, ListLink::hole(ValueKind::INT)) };
    bits
}

/// The terminator of the improper list `bits`, read through its terminator cell.
fn terminator_of(bits: u64) -> AnyValue {
    match cell_of(bits).tail() {
        ListTail::Terminator(_) => unsafe { cell_of(bits).tail().value() },
        other => panic!("expected a terminator, found {other:?}"),
    }
}

/// A terminator cell is an ordinary list cell to the collector: it is copied
/// with the cell that links to it, and the link keeps its flag, in a minor
/// collection and in the major one that follows.
#[test]
fn a_terminator_link_keeps_its_flag_through_a_minor_and_a_major_collection() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let improper = heap.alloc_list_cons_any(AnyValue::int(1), AnyValue::int(2));
    let improper = improper.heap_object_word().expect("a list");
    assert_eq!(terminator_of(improper), AnyValue::int(2));

    let (minor, stats) = collect_list(&mut heap, improper);
    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(stats.copied_bytes, 32, "the cell and its terminator cell are copied");
    assert_ne!(minor, improper);
    assert_eq!(terminator_of(minor), AnyValue::int(2));
    assert_eq!(cell_of(minor).head_value(), AnyValue::int(1));

    let ballast = list_of(&mut heap, 0, 200, EMPTY_LIST);
    let (_, stats) = collect_list(&mut heap, ballast);
    assert_eq!(stats.generation, Generation::Minor);
    let (major, stats) = collect_list(&mut heap, minor);
    assert_eq!(stats.generation, Generation::Major);
    assert_eq!(terminator_of(major), AnyValue::int(2));
}

/// A hole has no address to relocate: the collector forwards the cell and
/// leaves the flag and the empty address as they are.
#[test]
fn a_hole_link_keeps_its_flag_through_a_minor_and_a_major_collection() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let hole = hole_cell(&mut heap, 5);
    let (minor, stats) = collect_list(&mut heap, hole);
    assert_eq!(stats.generation, Generation::Minor);
    assert_ne!(minor, hole);
    assert_eq!(cell_of(minor).tail(), ListTail::Hole);

    let ballast = list_of(&mut heap, 0, 200, EMPTY_LIST);
    collect_list(&mut heap, ballast);
    let (major, stats) = collect_list(&mut heap, minor);
    assert_eq!(stats.generation, Generation::Major);
    assert_eq!(cell_of(major).tail(), ListTail::Hole);
    assert_eq!(cell_of(major).head_value(), AnyValue::int(5));
}

// An open field is written down by the collection that sees its destination
// open, so the next minor collection can read it before it reads anything
// else.

use super::destination::{FieldDestination, Layout};
use crate::any_value::{
    AnyValueRefPacking, ClosureDenotationId, closure_addr_from_tagged, closure_capture_raw_kind,
    closure_capture_set_raw_kind,
};

/// A closure holding `dest` as its one capture: the way a yielded builder
/// keeps its destination across a collection.
fn holding(heap: &mut Heap, dest: FieldDestination) -> AnyValueRef {
    let bits = heap.alloc_closure_slots(ClosureDenotationId::user(0), 0, 1, 0);
    let closure = closure_addr_from_tagged(bits).expect("closure");
    unsafe { closure_capture_set_raw_kind(closure, 0, dest.word(), ValueKind::DESTINATION) };
    root_of(bits)
}

/// The destination a closure from `holding` holds now.
fn held(holder: AnyValueRef) -> FieldDestination {
    let (raw, kind) = unsafe { closure_capture_raw_kind(holder.closure_addr().unwrap(), 0) };
    assert_eq!(kind, ValueKind::DESTINATION);
    FieldDestination::from_word(raw)
}

fn young_list(heap: &mut Heap, first: i64, len: i64) -> AnyValue {
    AnyValue::heap_ptr(
        list_addr_from_tagged(list_of(heap, first, len, EMPTY_LIST)).expect("list"),
        ValueKind::LIST,
    )
}

fn heads(mut list: AnyValueRef) -> Vec<i64> {
    let mut heads = Vec::new();
    while !list.is_empty_list() {
        let head = list_head_stored(list).unwrap();
        assert_eq!(head.kind, u64::from(ValueKind::INT.tag()), "an int head");
        heads.push(head.word as i64);
        list = list_tail_stored(list).unwrap().heap_ref();
    }
    heads
}

/// A container with one open field and a root for it: the container, the
/// holder of the destination, and how to read the field once it is filled.
struct OpenField {
    container: AnyValueRef,
    holder: AnyValueRef,
    layout: Layout,
}

impl OpenField {
    fn made(heap: &mut Heap, layout: Layout) -> Self {
        let (container, dest) = match layout {
            Layout::ListTail => {
                let (cell, dest) = heap.alloc_open_list_cell(AnyValue::int(7));
                (cell, dest)
            }
            Layout::StructField(_) => {
                let pair = heap.schemas.borrow_mut().tuple(2);
                let object = heap.alloc_struct(pair);
                let dest = unsafe {
                    heap.store_struct_field(object, 8, 24, AnyValue::int(7)).unwrap();
                    heap.open_struct_field(object, 1)
                };
                (AnyValueRef::from_heap_object(ValueKind::STRUCT, object).unwrap(), dest)
            }
            Layout::MapValue(_) => {
                let bits = heap.alloc_map_slots(&[(AnyValue::int(1), AnyValue::int(0))]);
                let node = crate::any_value::map_addr_from_tagged(bits).unwrap();
                let dest = unsafe { heap.open_map_value(node, 0) };
                (AnyValueRef::from_heap_object(ValueKind::MAP, node).unwrap(), dest)
            }
        };
        let holder = holding(heap, dest);
        Self {
            container,
            holder,
            layout,
        }
    }

    /// The value the field holds once filled.
    fn value(&self, heap: &mut Heap, container: AnyValueRef) -> AnyValueRef {
        match self.layout {
            Layout::ListTail => list_tail_stored(container).unwrap().heap_ref(),
            Layout::StructField(_) => heap.read_struct_field_stored(container, 8).unwrap().heap_ref(),
            Layout::MapValue(_) => match heap.read_map_value(container, AnyValue::int(1)) {
                Some(AnyValue::HeapRef(held)) => held,
                other => panic!("the map holds a heap value under 1, found {other:?}"),
            },
        }
    }
}

const EVERY_LAYOUT: [Layout; 3] = [Layout::ListTail, Layout::StructField(1), Layout::MapValue(0)];

#[test]
fn a_hole_open_across_a_minor_is_filled_young_and_survives_the_next_minor() {
    for layout in EVERY_LAYOUT {
        let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
        let open = OpenField::made(&mut heap, layout);
        let mut roots = [open.container, open.holder];
        let first = heap.collect_stats(&mut roots);
        assert_eq!(first.generation, Generation::Minor);
        assert_eq!(
            first.open_holes, 1,
            "{layout:?}: the collection wrote the open hole down"
        );

        let filled = young_list(&mut heap, 100, 3);
        heap.fill_destination(held(roots[1]), filled);

        // The destination is dead now: only the container is a root, so the
        // listed hole alone keeps the young list.
        let mut roots = [roots[0]];
        let second = heap.collect_stats(&mut roots);
        assert_eq!(second.generation, Generation::Minor, "{layout:?}");
        assert_eq!(second.copied_objects, 3, "{layout:?}: the young list was copied");
        assert_eq!(second.open_holes, 0, "{layout:?}: the hole is closed");
        let value = open.value(&mut heap, roots[0]);
        assert_eq!(heads(value), [102, 101, 100], "{layout:?}");
        let cell = value.list_addr().unwrap();
        assert!(!range().is_young(cell), "{layout:?}: the filled list is old now");
    }
}

#[test]
fn a_hole_still_open_at_the_next_minor_stays_listed_and_keeps_its_place() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let open = OpenField::made(&mut heap, Layout::ListTail);
    let mut roots = [open.container, open.holder];
    assert_eq!(heap.collect_stats(&mut roots).open_holes, 1);
    let second = heap.collect_stats(&mut roots);
    assert_eq!(second.generation, Generation::Minor);
    assert_eq!(second.open_holes, 1);
    assert_eq!(
        held(roots[1]).cell_addr(),
        roots[0].list_addr().unwrap(),
        "the destination names the cell the collection left"
    );
    assert_eq!(cell_of(roots[0].heap_object_word().unwrap()).tail(), ListTail::Hole);
}

/// Collect minor, minor, then the major the second minor makes due, keeping
/// `roots` and a ballast list that tips the heap into a major collection.
fn through_a_major(heap: &mut Heap, roots: &mut Vec<AnyValueRef>) -> GcStats {
    let ballast = root_of(list_of(heap, 0, 200, EMPTY_LIST));
    roots.push(ballast);
    assert_eq!(heap.collect_stats(roots).generation, Generation::Minor);
    let stats = heap.collect_stats(roots);
    assert_eq!(stats.generation, Generation::Major);
    roots.pop();
    stats
}

#[test]
fn a_major_collection_forwards_an_open_destination_and_lists_its_hole_again() {
    for layout in EVERY_LAYOUT {
        let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
        let open = OpenField::made(&mut heap, layout);
        let mut roots = vec![open.container, open.holder];
        let major = through_a_major(&mut heap, &mut roots);
        assert_eq!(major.open_holes, 1, "{layout:?}");
        assert!(heap.destination_is_open(held(roots[1])), "{layout:?}");
        assert_eq!(
            held(roots[1]).cell_addr() as u64,
            roots[0].raw_word() & AnyValueRefPacking::current().address_mask(),
            "{layout:?}: the destination was rebased onto the moved cell"
        );
        let filled = young_list(&mut heap, 5, 1);
        heap.fill_destination(held(roots[1]), filled);
        assert_eq!(heads(open.value(&mut heap, roots[0])), [5], "{layout:?}");
    }
}

#[test]
fn a_hole_open_across_a_major_and_filled_young_survives_the_minor_that_reads_the_rebuilt_list() {
    for layout in EVERY_LAYOUT {
        let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
        let open = OpenField::made(&mut heap, layout);
        let mut roots = vec![open.container, open.holder];
        assert_eq!(through_a_major(&mut heap, &mut roots).open_holes, 1);

        let filled = young_list(&mut heap, 40, 2);
        heap.fill_destination(held(roots[1]), filled);
        let mut roots = [roots[0]];
        let minor = heap.collect_stats(&mut roots);
        assert_eq!(minor.generation, Generation::Minor, "{layout:?}");
        assert_eq!(minor.copied_objects, 2, "{layout:?}");
        assert_eq!(heads(open.value(&mut heap, roots[0])), [41, 40], "{layout:?}");
    }
}

#[test]
fn a_dead_destinations_hole_keeps_its_value_until_the_next_major_and_no_longer() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let (cell, dest) = heap.alloc_open_list_cell(AnyValue::int(7));
    let mut roots = [cell, holding(&mut heap, dest)];
    assert_eq!(heap.collect_stats(&mut roots).open_holes, 1);
    let dest = held(roots[1]);

    // Nothing roots the cell or its destination, yet the listed hole is read.
    let filled = young_list(&mut heap, 10, 3);
    heap.fill_destination(dest, filled);
    let mut roots = [root_of(list_of(&mut heap, 0, 200, EMPTY_LIST))];
    let minor = heap.collect_stats(&mut roots);
    assert_eq!(minor.generation, Generation::Minor);
    assert_eq!(minor.copied_objects, 203, "the ballast and the floating three cells");
    assert_eq!(minor.open_holes, 0);

    let major = heap.collect_stats(&mut []);
    assert_eq!(major.generation, Generation::Major);
    assert_eq!(
        major.copied_objects, 0,
        "the major collection ignored the list and freed it all"
    );
    assert_eq!(major.live_bytes, 0);
}

#[test]
fn a_collection_leaves_a_destination_cell_unshared_and_a_rewrite_of_the_old_cell_copies_it() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let (cell, dest) = heap.alloc_open_list_cell(AnyValue::int(7));
    let mut roots = [cell, holding(&mut heap, dest)];
    heap.collect_stats(&mut roots);
    let (cell, dest) = (roots[0], held(roots[1]));
    assert!(
        !cell_of(cell.heap_object_word().unwrap()).aliased(),
        "a collection does not share what it keeps"
    );

    let rest = young_list(&mut heap, 1, 1);
    heap.fill_destination(dest, rest);
    assert!(!cell_of(cell.heap_object_word().unwrap()).aliased());

    let reused = heap
        .reuse_or_alloc_list_cons_raw_kind(cell, 9, ValueKind::INT, AnyValue::empty_list(), true)
        .unwrap();
    assert_ne!(reused, cell, "an old destination is copied, not rewritten in place");
    assert_eq!(heap.old_targets_copied(), 1);
    assert_eq!(heads(cell), [7, 1], "the destination cell still reads as it did");
    assert_eq!(heads(reused), [9]);
}

/// A shared cell is shared because a second holder may exist; a collection
/// neither adds that fact nor loses it.
#[test]
fn a_collection_leaves_each_cells_shared_mark_as_it_found_it() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let own = list_of(&mut heap, 1, 3, EMPTY_LIST);
    let published = list_of(&mut heap, 10, 3, EMPTY_LIST);
    unsafe { ListCons::share_spine(list_addr_from_tagged(published).unwrap()) };
    let mut roots = [root_of(own), root_of(published)];

    heap.collect_stats(&mut roots);

    let mut own_cells = roots[0];
    let mut published_cells = roots[1];
    for _ in 0..3 {
        assert!(!cell_of(own_cells.heap_object_word().unwrap()).aliased());
        assert!(cell_of(published_cells.heap_object_word().unwrap()).aliased());
        own_cells = list_tail_stored(own_cells).unwrap().heap_ref();
        published_cells = list_tail_stored(published_cells).unwrap().heap_ref();
    }
}

/// The age table, and not a mark the collector wrote, is what keeps a write
/// out of an old cell: the copy holds the new value, so the next minor
/// collection finds it. Written in place, the old cell would point at a young
/// list no minor collection looks for, and the list would be freed.
#[test]
fn a_rewrite_of_an_old_unshared_cell_copies_and_the_next_minor_collection_keeps_the_new_value() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut roots = [root_of(list_of(&mut heap, 1, 3, EMPTY_LIST))];
    heap.collect_stats(&mut roots);
    let old = roots[0];
    assert!(!range().is_young(list_addr_from_tagged(old.heap_object_word().unwrap()).unwrap()));

    let young_head = young_list(&mut heap, 40, 2);
    let rewritten = heap
        .reuse_or_alloc_list_cons_raw_kind(old, young_head.raw(), ValueKind::LIST, AnyValue::empty_list(), true)
        .unwrap();

    assert_ne!(rewritten, old, "the old cell is copied");
    assert_eq!(heap.old_targets_copied(), 1);
    assert_eq!(heads(old), [3, 2, 1], "the old cell is as it was");
    let mut roots = [rewritten];
    let minor = heap.collect_stats(&mut roots);
    assert_eq!(minor.generation, Generation::Minor);
    let head = list_head_stored(roots[0]).unwrap().heap_ref();
    assert_eq!(heads(head), [41, 40], "the new head survived the minor collection");
}

#[test]
fn a_young_unshared_cell_is_rewritten_in_place_after_a_collection() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut roots = [root_of(list_of(&mut heap, 1, 2, EMPTY_LIST))];
    heap.collect_stats(&mut roots);
    let young = root_of(cons(&mut heap, 5, EMPTY_LIST));

    let rewritten = heap
        .reuse_or_alloc_list_cons_raw_kind(young, 6, ValueKind::INT, AnyValue::empty_list(), true)
        .unwrap();

    assert_eq!(rewritten, young, "a young unshared cell is a reuse hit");
    assert_eq!(heads(rewritten), [6]);
    assert_eq!(heap.old_targets_copied(), 0);
}

/// The bytes of `root`'s object up to its last payload byte.
fn object_bytes(root: AnyValueRef, len: usize) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(root.addr() as *const u8, len) }.to_vec()
}

#[test]
fn a_copy_holds_every_byte_of_its_object_at_each_size() {
    // Inline bitstrings run from one 16-byte slot to 80 bytes, across the
    // 64-byte line where a copy stops being paired words and becomes a
    // library copy.
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let lens: Vec<usize> = (0..=SHARED_BIN_THRESHOLD_BYTES).collect();
    let mut roots: Vec<AnyValueRef> = lens
        .iter()
        .map(|&len| {
            let bytes: Vec<u8> = (0..len)
                .map(|i| (i as u8).wrapping_mul(37).wrapping_add(len as u8))
                .collect();
            root_of(
                heap.alloc_bitstring(&bytes, len as u64 * 8)
                    .heap_object_word()
                    .expect("inline bitstring"),
            )
        })
        .collect();
    let before: Vec<(usize, Vec<u8>)> = roots
        .iter()
        .zip(&lens)
        .map(|(root, &len)| (root.addr() as usize, object_bytes(*root, 8 + len)))
        .collect();
    heap.collect_stats(&mut roots[..]);
    for ((root, &len), (from, bytes)) in roots.iter().zip(&lens).zip(&before) {
        assert_ne!(root.addr() as usize, *from, "a {len}-byte bitstring moved");
        assert_eq!(
            &object_bytes(*root, 8 + len),
            bytes,
            "a {len}-byte bitstring's copy is whole"
        );
    }
}

#[test]
fn a_collection_scans_only_the_objects_whose_edges_wait() {
    // A leaf (an inline bitstring, a BinRef, a resource) holds nothing for the
    // scan to forward, and a view's one edge, its BinRef, is forwarded as the
    // view is copied. Of the six objects kept, only the two cells wait to be
    // scanned.
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let inline = heap.alloc_bitstring(&[1, 2, 3], 24);
    let shared = heap.alloc_bitstring(
        &[9; SHARED_BIN_THRESHOLD_BYTES + 1],
        (SHARED_BIN_THRESHOLD_BYTES as u64 + 1) * 8,
    );
    let resource = alloc_resource(&mut heap, ResourceHandle::new(1, TEST_DESTRUCTOR));
    let tail = cons(&mut heap, 2, EMPTY_LIST);
    let list = cons(&mut heap, 1, tail);
    let mut roots = [
        root_of(inline.heap_object_word().expect("inline bitstring")),
        root_of(shared.heap_object_word().expect("binary view")),
        root_of(heap_object_word(resource.as_raw(), ValueKind::RESOURCE)),
        root_of(list),
    ];
    let stats = heap.collect_stats(&mut roots);
    assert_eq!(
        stats.copied_objects, 6,
        "bitstring, view, BinRef, resource and two cells are kept"
    );
    assert_eq!(stats.scanned_objects, 2, "only the cells are scanned");
    let (_, bytes) = bytes_of(AnyValue::from_ref(roots[1]).expect("binary view"));
    assert_eq!(
        bytes,
        vec![9; SHARED_BIN_THRESHOLD_BYTES + 1],
        "the view still reads its buffer"
    );
}

/// A struct or map node that holds only immediates has nothing for the scan to
/// forward, so it is finished as it is copied and never listed on the
/// worklist. One that holds a list is listed, and its list is copied.
#[test]
fn a_struct_or_map_of_immediates_is_finished_at_its_copy_and_never_listed() {
    let registry = fresh_registry();
    let pair = registry.borrow_mut().register(Schema::tuple_of_arity(2));
    let mut heap = Heap::new(SIZE_TABLE[0], registry);
    let flat_tuple = heap.alloc_struct(pair);
    unsafe { heap.write_field_slot(flat_tuple, 0, AnyValue::int(1)) };
    unsafe { heap.write_field_slot(flat_tuple, 8, AnyValue::int(2)) };
    let flat_map = heap.alloc_map_slots(&[(AnyValue::int(1), AnyValue::int(10))]);
    let list = cons(&mut heap, 7, EMPTY_LIST);
    let holder = heap.alloc_struct(pair);
    unsafe { heap.write_field_slot(holder, 0, AnyValue::int(3)) };
    unsafe { heap.write_field_slot(holder, 8, AnyValue::from_ref(root_of(list)).expect("list value")) };
    let mut roots = [
        AnyValueRef::from_heap_object(ValueKind::STRUCT, flat_tuple).expect("flat tuple"),
        root_of(flat_map),
        AnyValueRef::from_heap_object(ValueKind::STRUCT, holder).expect("holder"),
    ];

    let stats = heap.collect_stats(&mut roots);

    assert_eq!(
        stats.copied_objects, 4,
        "both tuples, the map node and the cell are kept"
    );
    assert_eq!(stats.copied_cells, 1);
    assert_eq!(
        stats.scanned_objects, 2,
        "only the tuple holding a list, and the list's cell, are scanned"
    );
    let flat_tuple = roots[0].addr();
    assert_eq!(heap.read_field_slot(flat_tuple, 0), AnyValue::int(1));
    assert_eq!(heap.read_field_slot(flat_tuple, 8), AnyValue::int(2));
    assert_eq!(heap.read_map_value(roots[1], AnyValue::int(1)), Some(AnyValue::int(10)));
    let held = heap
        .read_struct_field_stored(roots[2], 8)
        .expect("held list")
        .heap_ref();
    assert_eq!(heads(held), vec![7], "the holder names the cell's copy");
}

/// The addresses of a list's cells, head first.
fn cell_addresses(mut list: AnyValueRef) -> Vec<usize> {
    let mut addresses = Vec::new();
    while !list.is_empty_list() {
        addresses.push(list.list_addr().unwrap() as usize);
        list = list_tail_stored(list).unwrap().heap_ref();
    }
    addresses
}

/// The blocks the last collection copied into and made old, in the order it
/// took them.
fn blocks_the_last_collection_filled(heap: &Heap) -> &[Block] {
    &heap.old_blocks[heap.retired_from..]
}

/// A list is copied spine first into the collection's cell region, so it lands
/// as one run in list order wherever allocation had put its cells, and the
/// scan reads the region by address: no cell is listed on the worklist.
#[test]
fn a_copied_list_lands_contiguous_in_list_order_and_never_on_the_worklist() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    // Each cell is consed in front of the last, so in from-space the list runs
    // backwards through memory. The list fills one smallest-class block.
    let len = (SIZE_TABLE[0] / 16) as i64;
    let list = list_of(&mut heap, 0, len, EMPTY_LIST);

    let (list, stats) = collect_list(&mut heap, list);

    assert_eq!(stats.copied_cells as i64, len);
    assert_eq!(
        blocks_the_last_collection_filled(&heap).len(),
        1,
        "one cell block holds the copy"
    );
    assert_eq!(
        stats.scanned_objects, stats.copied_cells,
        "every object scanned was a cell"
    );
    assert_eq!(heap.worklist.capacity(), 0, "the worklist never held an entry");
    let addresses = cell_addresses(root_of(list));
    assert!(
        addresses.windows(2).all(|pair| pair[1] == pair[0] + 16),
        "each cell's copy directly follows its predecessor's"
    );
    assert_eq!(heads(root_of(list)), (0..len).rev().collect::<Vec<_>>());
}

/// Lists share tails. The spine copy stops at a cell already copied and links
/// to its copy, so a shared tail is copied once and both lists name it.
#[test]
fn a_tail_two_lists_share_is_copied_once_and_both_name_the_copy() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let shared = list_of(&mut heap, 0, 3, EMPTY_LIST);
    let first = cons(&mut heap, 10, shared);
    let second = cons(&mut heap, 20, shared);
    let mut roots = [root_of(first), root_of(second)];

    let stats = heap.collect_stats(&mut roots);

    assert_eq!(stats.copied_cells, 5, "two heads and one shared tail of three");
    assert_eq!(
        list_tail_stored(roots[0]).unwrap().heap_ref().list_addr(),
        list_tail_stored(roots[1]).unwrap().heap_ref().list_addr(),
        "both lists continue in the one copy"
    );
    assert_eq!(heads(roots[0]), [10, 2, 1, 0]);
    assert_eq!(heads(roots[1]), [20, 2, 1, 0]);
}

/// A head that is itself a young list is copied when the scan reaches it: its
/// spine joins the cell region behind the cursor, where the same scan reads it.
/// A region that outgrows its first block continues in a block of the smallest
/// class, and the scan follows the copy across the boundary.
#[test]
fn lists_held_as_heads_are_copied_and_scanned_across_cell_blocks() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    // The outer spine alone fills a smallest-class block; the inner lists
    // must continue past it.
    let outer_len = (SIZE_TABLE[0] / 16) as i64;
    let mut outer = EMPTY_LIST;
    for i in 0..outer_len {
        let inner = young_list(&mut heap, 10 * i, 2);
        outer = heap.alloc_list_cons_slot(inner, outer);
    }

    let (outer, stats) = collect_list(&mut heap, outer);

    assert_eq!(stats.generation, Generation::Minor);
    assert_eq!(
        stats.copied_cells as i64,
        3 * outer_len,
        "each outer cell and its two inner cells"
    );
    assert_eq!(heap.worklist.capacity(), 0, "no cell was listed on the worklist");
    let mut cell = root_of(outer);
    for i in (0..outer_len).rev() {
        assert_eq!(heads(list_head_stored(cell).unwrap().heap_ref()), [10 * i + 1, 10 * i]);
        cell = list_tail_stored(cell).unwrap().heap_ref();
    }
    assert!(cell.is_empty_list());
    let blocks = blocks_the_last_collection_filled(&heap);
    assert!(blocks.len() >= 2, "the copy outgrew its first cell block");
    assert_eq!(
        blocks[0].capacity, SIZE_TABLE[0],
        "a first minor's guess is the smallest class"
    );
    assert_eq!(
        blocks[1].capacity, SIZE_TABLE[0],
        "the blocks after it climb from the smallest class"
    );
}

/// A minor collection copies into the room the last collection left in the
/// block its cell region ended in, before it takes a new block. A run of small
/// minors fills one block instead of leaving a partly filled block each: four
/// cells a round, far less than the smallest block holds, all land in the one
/// block the first minor took.
#[test]
fn small_minors_fill_one_block_instead_of_leaving_one_each() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let mut list = EMPTY_LIST;
    let mut first_block = None;
    for round in 0..12 {
        list = list_of(&mut heap, 4 * round, 4, list);
        let (next, stats) = collect_list(&mut heap, list);
        list = next;
        assert_eq!(
            stats.generation,
            Generation::Minor,
            "the live list stays below the major trigger"
        );
        assert_eq!(stats.copied_cells, 4, "a minor copies the round's young cells");
        assert_eq!(
            stats.blocks_after, 1,
            "round {round}: every copy lands in one old block"
        );
        let block = heap.old_blocks[0];
        assert_eq!(
            block.fill(),
            64 * (round as usize + 1),
            "round {round}: the block holds every round's cells"
        );
        assert_eq!(
            *first_block.get_or_insert(block.start),
            block.start,
            "the block is the first minor's"
        );
    }
}

/// A collection sizes the first cell block it takes from the cells
/// collections like it copied: a minor from the cells the last minor copied,
/// less the room it resumes in, a major from the cells old blocks hold, all of
/// which survive here. Each round conses `round` young cells onto the one live
/// list, more than any room holds.
#[test]
fn the_first_cell_block_is_sized_from_the_cells_like_collections_copied() {
    let mut heap = Heap::new(SIZE_TABLE[0], fresh_registry());
    let round = (3 * SIZE_TABLE[0] / 16) as i64;
    let mut list = EMPTY_LIST;
    let mut old_cells = 0;
    let (mut minors, mut majors) = (0, 0);
    while minors < 2 || majors < 1 {
        list = list_of(&mut heap, 0, round, list);
        let (next, stats) = collect_list(&mut heap, list);
        list = next;
        let guess = match stats.generation {
            Generation::Minor if minors == 0 => 0,
            Generation::Minor => round as usize * 16,
            Generation::Major => old_cells * 16,
        };
        let resumed = heap.resumed[1];
        let room = resumed.capacity - resumed.fill();
        let taken = blocks_the_last_collection_filled(&heap)
            .iter()
            .find(|block| block.start != resumed.start)
            .expect("the copy outgrew any room it resumed in");
        assert_eq!(
            taken.capacity,
            pick_tip_capacity(guess.saturating_sub(room).max(SIZE_TABLE[0])),
            "{:?} after {minors} minors and {majors} majors",
            stats.generation
        );
        match stats.generation {
            Generation::Minor => minors += 1,
            Generation::Major => majors += 1,
        }
        old_cells += round as usize;
    }
}
