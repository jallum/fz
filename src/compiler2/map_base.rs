//! What a type says about whether a value is a map, and what the compiler may
//! claim about a map base from it.
//!
//! A map update and a field read ask a question of their base: is it a map? The compiler answers from two
//! types. The one *at the site* is what the walk holds there, possibly narrowed
//! by a clause head, a guard or an `if` arm. The one the base *entered* with is
//! what the caller passed, before any such narrowing. A fault the narrowing
//! alone proved is no fault of the program: the narrowed path may be one no
//! caller takes. So the verdict reads the entry type.
//!
//! Only three facts about a type matter to the verdict, so only three are
//! kept: it holds a map, it holds a non-map, it is dynamic (`any`). They join
//! by `or`, which is monotone and finite, and so rows and walk scopes can carry
//! them without the towers a carried `Ty` would grow.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use super::identity::FunctionId;
use super::types::{Ty, Types};
use crate::diag::{Diagnostic, codes};
use crate::source::Span;

use super::body::{MapAccess, MapBaseSite};

/// What a type admits, as far as "is it a map?" asks.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(crate) struct MapReach {
    maps: bool,
    others: bool,
    dynamic: bool,
}

impl MapReach {
    /// A value of no type: it never arrives.
    pub(crate) const NONE: Self = Self {
        maps: false,
        others: false,
        dynamic: false,
    };

    /// What `ty` admits. A type still carrying variables is not yet known, so
    /// it is dynamic: nothing may be claimed from it.
    pub(crate) fn of(types: &mut Types, ty: &Ty) -> Self {
        if types.is_empty(ty) {
            return Self::NONE;
        }
        if types.has_vars(ty) || types.is_top(ty) {
            return Self {
                maps: true,
                others: true,
                dynamic: true,
            };
        }
        let map_top = types.map_top();
        let maps = types.intersect(*ty, map_top);
        Self {
            maps: !types.is_empty(&maps),
            others: !types.is_subtype(ty, &map_top),
            dynamic: false,
        }
    }

    pub(crate) fn is_dynamic(self) -> bool {
        self.dynamic
    }

    pub(crate) fn join(self, other: Self) -> Self {
        Self {
            maps: self.maps || other.maps,
            others: self.others || other.others,
            dynamic: self.dynamic || other.dynamic,
        }
    }

    /// Whether `other` adds anything to `self`.
    pub(crate) fn grows_by(self, other: Self) -> bool {
        self.join(other) != self
    }
}

/// A call in user code that handed a library function a value. A warning
/// proven inside the library reaches the user here, at the call that made the
/// library's entry type, naming the library function it called.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct UserCall {
    pub(crate) span: Span,
    pub(crate) callee: FunctionId,
}

/// What a value admitted where its callers passed it, and which user calls
/// stand behind that.
///
/// `calls` names each user call that handed a library function this value,
/// with what it passed; `rest` is everything no user call accounts for (a user
/// function's caller, a value a library function derived). A library function
/// that passes its parameter on to another library function passes `calls`
/// unchanged, so the origin is the outermost user call however many library
/// frames lie between. The set is bounded by the program's user call sites,
/// and it only grows as rows merge.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(crate) struct Entered {
    rest: MapReach,
    calls: BTreeMap<UserCall, MapReach>,
}

impl From<MapReach> for Entered {
    fn from(rest: MapReach) -> Self {
        Self {
            rest,
            calls: BTreeMap::new(),
        }
    }
}

impl Entered {
    /// What `call` handed its callee: the call's own fact, with nothing else
    /// standing behind it.
    pub(crate) fn by_call(call: UserCall, passed: MapReach) -> Self {
        Self {
            rest: MapReach::NONE,
            calls: BTreeMap::from([(call, passed)]),
        }
    }

    /// Everything the value admitted, whichever call sent it.
    pub(crate) fn reach(&self) -> MapReach {
        self.calls.values().fold(self.rest, |all, passed| all.join(*passed))
    }

    pub(crate) fn rest(&self) -> MapReach {
        self.rest
    }

    pub(crate) fn calls(&self) -> impl Iterator<Item = (&UserCall, MapReach)> {
        self.calls.iter().map(|(call, passed)| (call, *passed))
    }

    pub(crate) fn has_calls(&self) -> bool {
        !self.calls.is_empty()
    }

    /// Takes in what `other` says. Answers whether this grew.
    pub(crate) fn absorb(&mut self, other: &Self) -> bool {
        let mut grew = self.rest.grows_by(other.rest);
        self.rest = self.rest.join(other.rest);
        for (call, passed) in &other.calls {
            match self.calls.entry(*call) {
                Entry::Vacant(slot) => {
                    slot.insert(*passed);
                    grew = true;
                }
                Entry::Occupied(mut slot) if slot.get().grows_by(*passed) => {
                    let joined = slot.get().join(*passed);
                    slot.insert(joined);
                    grew = true;
                }
                Entry::Occupied(_) => {}
            }
        }
        grew
    }

    /// This, plus whatever of `typed` it does not already cover.
    pub(crate) fn covering(mut self, typed: MapReach) -> Self {
        if self.reach().grows_by(typed) {
            self.rest = self.rest.join(typed);
        }
        self
    }
}

/// Column-wise join of two equally long entry rows.
pub(crate) fn join_entry_rows(into: &mut [Entered], other: &[Entered]) -> bool {
    let mut grew = false;
    for (slot, entered) in into.iter_mut().zip(other) {
        grew |= slot.absorb(entered);
    }
    grew
}

/// What the compiler may say about a base.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BaseVerdict {
    /// A map, or a type the compiler cannot claim anything of: Elixir's result
    /// stands and nothing is reported.
    Silent,
    /// Known, partly outside the maps: warn, then Elixir's result at run time.
    Warn,
    /// Known, and no map in it: refuse.
    Error,
}

/// The verdict on a base whose type at the site admits `at_site`, and which
/// entered the function admitting `entered`.
///
/// - the site's type holds no non-map: silent;
/// - the base entered dynamic (an earned or declared `any`): silent, whatever
///   a clause head or guard has since narrowed it to;
/// - the base entered holding no map: an error;
/// - otherwise it entered known and partly outside the maps: a warning.
pub(crate) fn base_verdict(at_site: MapReach, entered: MapReach) -> BaseVerdict {
    if !at_site.others || entered.dynamic {
        BaseVerdict::Silent
    } else if !entered.maps {
        BaseVerdict::Error
    } else {
        BaseVerdict::Warn
    }
}

/// What the walk saw of one map-base site under one input row: the join over
/// every scope that reached it.
#[derive(Debug, Clone)]
pub(crate) struct BaseObservation {
    pub(crate) site: MapBaseSite,
    /// The row's entry types, which tell the rows of different callers apart.
    pub(crate) row: std::rc::Rc<[Entered]>,
    pub(crate) at_site: MapReach,
    /// The base's type as printed for the error, joined over scopes.
    pub(crate) shown: Option<Ty>,
    pub(crate) entered: Entered,
}

impl BaseObservation {
    /// The verdict on what no user call accounts for. A base that user calls
    /// account for entirely is judged at those calls instead.
    pub(crate) fn verdict(&self) -> BaseVerdict {
        if self.entered.has_calls() && self.entered.rest() == MapReach::NONE {
            return BaseVerdict::Silent;
        }
        base_verdict(self.at_site, self.entered.rest())
    }

    /// The verdict on each user call that handed the base's function a value.
    /// A call that passed no non-map has nothing to answer for, however the
    /// function's other callers fare.
    pub(crate) fn call_verdicts(&self) -> impl Iterator<Item = (UserCall, BaseVerdict)> + '_ {
        self.entered.calls().map(|(call, passed)| {
            let verdict = if passed.others {
                base_verdict(self.at_site, passed)
            } else {
                BaseVerdict::Silent
            };
            (*call, verdict)
        })
    }
}

pub(crate) fn not_a_map_error(types: &Types, site: &MapBaseSite, base_ty: &Ty) -> Diagnostic {
    let observed = types.display_for_diag(base_ty);
    let (what, base) = site_words(site);
    Diagnostic::error(
        codes::TYPE_NOT_A_MAP,
        format!("{what}, but {base} is never one: {observed}"),
        site.span,
    )
    .with_label(format!("this {}'s base is not a map", site_noun(site)))
}

pub(crate) fn maybe_not_a_map_warning(site: &MapBaseSite) -> Diagnostic {
    let (what, base) = site_words(site);
    Diagnostic::warning(
        codes::TYPE_MAYBE_NOT_A_MAP,
        format!("{what}, but {base} may not be one"),
        site.span,
    )
    .with_label(format!("this {}'s base may not be a map", site_noun(site)))
}

/// The warning for a user call that handed `callee` a value that may not be a
/// map, where `callee` reads or updates it as a map.
pub(crate) fn maybe_not_a_map_warning_at_call(site: &MapBaseSite, call: &UserCall, callee: &str) -> Diagnostic {
    let (what, _) = site_words(site);
    Diagnostic::warning(
        codes::TYPE_MAYBE_NOT_A_MAP,
        format!("this call hands `{callee}` a value that may not be a map, and there {what}"),
        call.span,
    )
    .with_label("this call's argument may not be a map")
}

/// The error for a user call that handed `callee` a value that is never a
/// map, where `callee` reads or updates it as a map.
pub(crate) fn not_a_map_error_at_call(site: &MapBaseSite, call: &UserCall, callee: &str) -> Diagnostic {
    let (what, _) = site_words(site);
    Diagnostic::error(
        codes::TYPE_NOT_A_MAP,
        format!("this call hands `{callee}` a value that is never a map, and there {what}"),
        call.span,
    )
    .with_label("this call's argument is never a map")
}

fn site_noun(site: &MapBaseSite) -> &'static str {
    match site.access {
        MapAccess::Update => "update",
        MapAccess::FieldRead { .. } => "read",
    }
}

/// What the site does to a map, as written, and how the message names its base.
fn site_words(site: &MapBaseSite) -> (String, String) {
    let base = site.base.as_deref();
    let named = base.map_or_else(|| "its base".to_string(), |name| format!("`{name}`"));
    let what = match &site.access {
        MapAccess::Update => format!("`%{{{} | ...}}` updates a map", base.unwrap_or("base")),
        MapAccess::FieldRead { field } => match base {
            Some(name) => format!("`{name}.{field}` reads a field of a map"),
            None => format!("`.{field}` reads a field of a map"),
        },
    };
    (what, named)
}

#[cfg(test)]
#[path = "map_base_test.rs"]
mod map_base_test;
