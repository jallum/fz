//! A table that only grows, read through a shared reference.
//!
//! An element is placed once, by `push`, and is never moved, changed or freed
//! while the table lives. `get` therefore hands out a plain `&T` that stays
//! valid across any number of later pushes, with no borrow flag to take.

use std::cell::UnsafeCell;

/// Elements in push order, each in an allocation of its own that the table
/// owns through a raw pointer. A null pointer marks an index with no element.
pub(crate) struct GrowOnly<T> {
    slots: UnsafeCell<Vec<*mut T>>,
}

impl<T> Default for GrowOnly<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for GrowOnly<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list()
            .entries((0..self.len()).map(|index| self.get(index)))
            .finish()
    }
}

impl<T> Drop for GrowOnly<T> {
    fn drop(&mut self) {
        for &element in self.slots.get_mut().iter().filter(|element| !element.is_null()) {
            // SAFETY: `push` made each non-null pointer with `Box::into_raw`
            // and nothing else frees it.
            drop(unsafe { Box::from_raw(element) });
        }
    }
}

impl<T> GrowOnly<T> {
    pub(crate) fn new() -> Self {
        Self {
            slots: UnsafeCell::new(Vec::new()),
        }
    }

    /// How many indexes the table holds, elements and gaps.
    pub(crate) fn len(&self) -> usize {
        // SAFETY: see `get`.
        unsafe { (&*self.slots.get()).len() }
    }

    /// Place `element` at the next index; `None` leaves that index empty.
    pub(crate) fn push(&self, element: Option<T>) {
        let element = element.map_or(std::ptr::null_mut(), |element| Box::into_raw(Box::new(element)));
        // SAFETY: see `get`.
        unsafe { (&mut *self.slots.get()).push(element) }
    }

    /// The element at `index`, if there is one.
    pub(crate) fn get(&self, index: usize) -> Option<&T> {
        // SAFETY: three facts make the accesses to `slots` sound.
        // 1. An element lives in its own allocation, made by `push` and freed
        //    only by `drop`, and no code moves, replaces or frees it between
        //    the two. Growing the `Vec` moves pointers, not elements, so the
        //    `&T` returned here, which names the element and not the `Vec`'s
        //    buffer, is valid for as long as `self` is.
        // 2. The `&Vec` made here and the `&mut Vec` made by `push` each end
        //    before their function returns and run no other code, so the two
        //    never overlap, and no reference into the buffer outlives a push.
        // 3. `UnsafeCell` makes this type `!Sync` and the raw pointers make it
        //    `!Send`: no other thread can reach the table.
        let element = unsafe { (&*self.slots.get()).get(index).copied()? };
        unsafe { element.as_ref() }
    }
}

#[cfg(test)]
#[path = "grow_only_test.rs"]
mod grow_only_test;
