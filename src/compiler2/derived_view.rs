//! A view of an immutable value, derived once and kept beside it.

use std::cell::OnceCell;
use std::fmt;

/// Derived the first time anyone asks and remembered with the value it is a
/// view of. That value never changes once published, so the view cannot go
/// stale; it takes no part in what makes two values equal.
pub(crate) struct DerivedView<T>(OnceCell<T>);

impl<T> DerivedView<T> {
    pub(super) fn get_or_derive(&self, derive: impl FnOnce() -> T) -> &T {
        self.0.get_or_init(derive)
    }
}

impl<T> Default for DerivedView<T> {
    fn default() -> Self {
        Self(OnceCell::new())
    }
}

impl<T> PartialEq for DerivedView<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl<T> Clone for DerivedView<T> {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl<T> fmt::Debug for DerivedView<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("DerivedView")
    }
}
