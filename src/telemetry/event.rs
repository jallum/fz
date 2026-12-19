//! Event payload containers and the construction macros.
//!
//! `Measurements` and `Metadata` are the same shape — a small inline-allocated
//! vector of `(static-key, Value)` pairs — but stay as distinct types so emit
//! sites and handlers can tell numeric measurements apart from contextual
//! metadata without convention or comment.
//!
//! The `measurements!` and `metadata!` macros wrap construction so callers
//! write `measurements!{count: 3, ns: 1421}` instead of building the vector
//! by hand.

use smallvec::SmallVec;

use super::value::Value;

pub type KvVec<'a> = SmallVec<[(&'static str, Value<'a>); 4]>;

macro_rules! kv_newtype {
    ($name:ident) => {
        #[derive(Debug, Clone, Default)]
        pub struct $name<'a>(pub KvVec<'a>);

        impl<'a> $name<'a> {
            pub fn new() -> Self {
                Self(SmallVec::new())
            }

            /// Pairs whose keys are computed: each is checked against the
            /// keys before it, in every build.
            pub fn from_pairs(pairs: impl IntoIterator<Item = (&'static str, Value<'a>)>) -> Self {
                let pairs: KvVec<'a> = pairs.into_iter().collect();
                assert!(
                    pairs
                        .iter()
                        .enumerate()
                        .all(|(index, (key, _))| pairs[..index].iter().all(|(prior, _)| prior != key)),
                    "duplicate telemetry key"
                );
                Self(pairs)
            }

            /// Pairs whose keys the macro proved distinct when it was
            /// compiled ([`keys_are_distinct`]).
            #[doc(hidden)]
            pub fn from_distinct_pairs(pairs: impl IntoIterator<Item = (&'static str, Value<'a>)>) -> Self {
                Self(pairs.into_iter().collect())
            }

            pub fn iter(&self) -> std::slice::Iter<'_, (&'static str, Value<'a>)> {
                self.0.iter()
            }

            pub fn get(&self, key: &str) -> Option<&Value<'a>> {
                self.0.iter().find_map(|(k, v)| (*k == key).then_some(v))
            }

            #[cfg(test)]
            pub fn durable_owned(&self) -> $name<'static> {
                $name(
                    self.0
                        .iter()
                        .filter_map(|(k, v)| v.to_owned_durable().map(|v| (*k, v)))
                        .collect(),
                )
            }

            #[cfg(test)]
            pub fn len(&self) -> usize {
                self.0.len()
            }
        }
    };
}

kv_newtype!(Measurements);
kv_newtype!(Metadata);

/// Whether no two of `keys` are equal: evaluated when `measurements!` and
/// `metadata!` are compiled, so a call that repeats a key does not build.
#[doc(hidden)]
pub const fn keys_are_distinct(keys: &[&str]) -> bool {
    let mut later = 0;
    while later < keys.len() {
        let mut earlier = 0;
        while earlier < later {
            if same_key(keys[earlier], keys[later]) {
                return false;
            }
            earlier += 1;
        }
        later += 1;
    }
    true
}

const fn same_key(left: &str, right: &str) -> bool {
    let (left, right) = (left.as_bytes(), right.as_bytes());
    if left.len() != right.len() {
        return false;
    }
    let mut at = 0;
    while at < left.len() {
        if left[at] != right[at] {
            return false;
        }
        at += 1;
    }
    true
}

/// Build a `Measurements` value from a key/value list.
///
/// ```ignore
/// measurements!{count: 3, elapsed_ns: 1421u64}
/// ```
///
/// Each key is an identifier (stringified via `stringify!`); each value
/// is anything implementing `Into<Value>`. Empty `measurements!{}` is valid.
#[macro_export]
macro_rules! measurements {
    () => { $crate::telemetry::Measurements::new() };
    ($($k:ident: $v:expr),+ $(,)?) => {{
        const _: () = assert!(
            $crate::telemetry::keys_are_distinct(&[$(stringify!($k)),+]),
            "duplicate telemetry key"
        );
        $crate::telemetry::Measurements::from_distinct_pairs([
            $((stringify!($k), $crate::telemetry::Value::from($v))),+
        ])
    }};
}

/// Build a `Metadata` value from a key/value list. Same shape as
/// `measurements!`; kept separate so the two channels stay typed-apart.
#[macro_export]
macro_rules! metadata {
    () => { $crate::telemetry::Metadata::new() };
    ($($k:ident: $v:expr),+ $(,)?) => {{
        const _: () = assert!(
            $crate::telemetry::keys_are_distinct(&[$(stringify!($k)),+]),
            "duplicate telemetry key"
        );
        $crate::telemetry::Metadata::from_distinct_pairs([
            $((stringify!($k), $crate::telemetry::Value::from($v))),+
        ])
    }};
}

#[cfg(test)]
#[path = "event_test.rs"]
mod event_test;
