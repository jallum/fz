//! A first-in first-out queue whose oldest entry lives inline.
//!
//! A process's queues almost never hold more than one entry: a parked receive
//! is woken by the one gift that matches it, and a mailbox holds the odd miss.
//! The oldest entry sits in a slot of the queue itself, so such a queue
//! allocates nothing, and a second entry spills to a `VecDeque` that keeps
//! arrival order behind the slot.
//!
//! The slot is never empty while the spill is not: popping the front moves the
//! spill's oldest into it, so the front is always the slot.

use std::collections::VecDeque;

pub struct SlotQueue<T> {
    first: Option<T>,
    rest: VecDeque<T>,
}

impl<T> Default for SlotQueue<T> {
    fn default() -> Self {
        Self {
            first: None,
            rest: VecDeque::new(),
        }
    }
}

impl<T> SlotQueue<T> {
    pub fn len(&self) -> usize {
        usize::from(self.first.is_some()) + self.rest.len()
    }

    pub fn is_empty(&self) -> bool {
        self.first.is_none()
    }

    pub fn push_back(&mut self, entry: T) {
        if self.first.is_none() {
            self.first = Some(entry);
        } else {
            self.rest.push_back(entry);
        }
    }

    pub fn pop_front(&mut self) -> Option<T> {
        if self.rest.is_empty() {
            return self.first.take();
        }
        std::mem::replace(&mut self.first, self.rest.pop_front())
    }

    pub fn front(&self) -> Option<&T> {
        self.first.as_ref()
    }

    /// The entry at `index`, counting from the oldest.
    pub fn get(&self, index: usize) -> Option<&T> {
        match index {
            0 => self.first.as_ref(),
            _ => self.rest.get(index - 1),
        }
    }

    /// Remove the entry at `index`, counting from the oldest; the entries
    /// behind it keep their order.
    pub fn remove(&mut self, index: usize) -> Option<T> {
        match index {
            0 => self.pop_front(),
            _ => self.rest.remove(index - 1),
        }
    }

    /// The entries, oldest first.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.first.iter().chain(self.rest.iter())
    }

    /// Drop every entry, keeping the spill's storage.
    pub fn clear(&mut self) {
        self.first = None;
        self.rest.clear();
    }
}

#[cfg(test)]
#[path = "slot_queue_test.rs"]
mod slot_queue_test;
