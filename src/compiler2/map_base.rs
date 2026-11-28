//! What a type says about whether a value is a map, and what the compiler may
//! claim about a map base from it.
//!
//! A map update (and, as they move onto the same check, a field or index read)
//! asks a question of its base: is it a map? The compiler answers from two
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

use super::types::{Ty, Types};
use crate::diag::{Diagnostic, codes};

use super::body::MapBaseSite;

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

/// Column-wise join of two equally long reach rows.
pub(crate) fn join_reach_rows(into: &mut [MapReach], other: &[MapReach]) -> bool {
    let mut grew = false;
    for (slot, reach) in into.iter_mut().zip(other) {
        if slot.grows_by(*reach) {
            *slot = slot.join(*reach);
            grew = true;
        }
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

/// What the walk saw of one map-update site under one input row: the join over
/// every scope that reached it.
#[derive(Debug, Clone)]
pub(crate) struct BaseObservation {
    pub(crate) site: MapBaseSite,
    /// The row's entry types, which tell the rows of different callers apart.
    pub(crate) row: std::rc::Rc<[MapReach]>,
    pub(crate) at_site: MapReach,
    /// The base's type as printed for the error, joined over scopes.
    pub(crate) shown: Option<Ty>,
    pub(crate) entered: MapReach,
}

impl BaseObservation {
    pub(crate) fn verdict(&self) -> BaseVerdict {
        base_verdict(self.at_site, self.entered)
    }
}

pub(crate) fn not_a_map_error(types: &Types, site: &MapBaseSite, base_ty: &Ty) -> Diagnostic {
    let observed = types.display_for_diag(base_ty);
    let (written, base) = base_words(site);
    Diagnostic::error(
        codes::TYPE_NOT_A_MAP,
        format!("`%{{{written} | ...}}` updates a map, but {base} is never one: {observed}"),
        site.span,
    )
    .with_label("this update's base is not a map")
}

pub(crate) fn maybe_not_a_map_warning(site: &MapBaseSite) -> Diagnostic {
    let (written, base) = base_words(site);
    Diagnostic::warning(
        codes::TYPE_MAYBE_NOT_A_MAP,
        format!("`%{{{written} | ...}}` updates a map, but {base} may not be one"),
        site.span,
    )
    .with_label("this update's base may not be a map")
}

fn base_words(site: &MapBaseSite) -> (&str, String) {
    match &site.base {
        Some(name) => (name.as_str(), format!("`{name}`")),
        None => ("base", "its base".to_string()),
    }
}

#[cfg(test)]
#[path = "map_base_test.rs"]
mod map_base_test;
