use super::SlotQueue;
use crate::alloc_probe::allocations_during;

/// Intent: a queue that never holds a second entry allocates nothing, however
/// often it is filled and emptied.
#[test]
fn a_queue_of_one_allocates_nothing() {
    let mut queue = SlotQueue::<[u64; 25]>::default();
    let ((), allocations) = allocations_during(|| {
        for round in 0..5 {
            queue.push_back([round; 25]);
            assert_eq!(queue.pop_front(), Some([round; 25]));
        }
    });
    assert_eq!(allocations, 0);
}

/// Intent: entries leave in the order they arrived, across the inline slot
/// and the spill, however pushes and pops interleave.
#[test]
fn entries_leave_in_arrival_order_across_the_slot_and_the_spill() {
    let mut queue = SlotQueue::default();
    for n in 0..4 {
        queue.push_back(n);
    }
    assert_eq!(queue.pop_front(), Some(0));
    queue.push_back(4);
    assert_eq!(queue.iter().copied().collect::<Vec<_>>(), [1, 2, 3, 4]);
    let drained: Vec<i32> = std::iter::from_fn(|| queue.pop_front()).collect();
    assert_eq!(drained, [1, 2, 3, 4]);
    assert!(queue.is_empty());
}

/// Intent: an index counts from the oldest entry whether it sits in the slot
/// or the spill, and removing one keeps the rest in order.
#[test]
fn an_index_counts_from_the_oldest_and_a_removal_keeps_the_order() {
    let mut queue = SlotQueue::default();
    for n in 10..14 {
        queue.push_back(n);
    }
    assert_eq!((queue.get(0), queue.get(2), queue.get(4)), (Some(&10), Some(&12), None));
    assert_eq!(queue.remove(2), Some(12));
    assert_eq!(queue.remove(0), Some(10));
    assert_eq!(queue.iter().copied().collect::<Vec<_>>(), [11, 13]);
    assert_eq!((queue.len(), queue.front()), (2, Some(&11)));
    queue.clear();
    assert_eq!((queue.len(), queue.front()), (0, None));
}

/// Intent: popping the lone entry leaves the queue empty, and a queue whose
/// spill has drained takes its next entry into the slot again, so the lone
/// entry path and the promoting path agree on arrival order.
#[test]
fn a_drained_spill_leaves_the_slot_taking_the_next_entry() {
    let mut queue = SlotQueue::default();
    queue.push_back(1);
    assert_eq!(queue.pop_front(), Some(1));
    assert_eq!(queue.pop_front(), None);
    queue.push_back(2);
    queue.push_back(3);
    assert_eq!(queue.pop_front(), Some(2));
    assert_eq!(queue.pop_front(), Some(3));
    assert!(queue.is_empty());
    queue.push_back(4);
    assert_eq!((queue.len(), queue.front()), (1, Some(&4)));
}
