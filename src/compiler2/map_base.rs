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

use super::types::{Ty, Types};
use crate::diag::{Diagnostic, codes};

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

/// What the walk saw of one map-base site under one input row: the join over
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
