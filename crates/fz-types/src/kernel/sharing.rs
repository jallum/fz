//! Writing each repeated part of a type once.
//!
//! A type built by sharing holds few distinct handles and unfolds to a tree
//! exponential in its depth. A renderer that writes every part where it
//! occurs therefore writes text the size of the tree. Both renderers instead
//! bind a compound type that occurs in several places, and name it wherever
//! it occurs, when that is shorter than writing it out at each place:
//!
//! ```text
//! let $0 = {{int, int}, {int, int}} in {{$0, $0}, {$0, $0}}
//! ```
//!
//! A rendering is three walks of the renderer's own: one counts the places
//! each compound type occurs in, one writes each shared type's text, and one
//! writes the whole. Shared types are resolved by level, from the leaves up,
//! so a shared type's text is written only after every shared type it names
//! has its final name or text. Within a level they are taken in the order of
//! their texts, so the numbering, and any text a renderer sorts, is read from
//! structure rather than from the order the walk met them in.
//!
//! Only types outside any recursion are bound. Such a type cannot reach a
//! binder above it, or it would be part of that recursion, so its text is the
//! same wherever it is written.

use std::sync::Arc;

use super::{Ty, TyCtx};
use crate::fast_hash::HashMap;

/// A renderer whose walk consults [`Sharing`] at each compound type outside
/// any recursion.
pub(super) trait SharedWalk {
    fn sharing(&mut self) -> &mut Sharing;

    /// The text of `ty`, from the walk the renderer always takes.
    fn walk(&mut self, ty: Ty) -> String;

    /// The text of the shared `ty` itself, written outside every binder.
    fn shared_body(&mut self, ty: Ty) -> String;
}

/// What a walk does at a compound type outside any recursion.
#[derive(Default)]
pub(super) enum Sharing {
    /// Writes it.
    #[default]
    Off,
    /// Counts the places it occurs in and which compound types its text
    /// names; one met again is not walked again.
    Count {
        counts: HashMap<Ty, usize>,
        parents: Vec<Ty>,
        names: HashMap<Ty, Vec<Ty>>,
    },
    /// Writes each resolved shared type as its name or its text.
    Write { resolved: HashMap<Ty, Arc<str>> },
}

impl Sharing {
    /// Whether this walk writes every type out, as a walk without sharing does.
    pub(super) fn is_off(&self) -> bool {
        matches!(self, Self::Off)
    }

    /// What to write for `ty` in place of walking it, if anything: nothing
    /// for a type already counted, and its resolution for a resolved one.
    /// When this is `None` the walk writes `ty`, between [`Self::enter`] and
    /// [`Self::leave`].
    pub(super) fn occurrence(&mut self, ty: Ty) -> Option<Arc<str>> {
        match self {
            Self::Off => None,
            Self::Count { counts, parents, names } => {
                if let Some(parent) = parents.last() {
                    names.entry(*parent).or_default().push(ty);
                }
                let count = counts.entry(ty).or_default();
                *count += 1;
                (*count > 1).then(|| Arc::from(""))
            }
            Self::Write { resolved } => resolved.get(&ty).cloned(),
        }
    }

    pub(super) fn enter(&mut self, ty: Ty) {
        if let Self::Count { parents, .. } = self {
            parents.push(ty);
        }
    }

    pub(super) fn leave(&mut self) {
        if let Self::Count { parents, .. } = self {
            parents.pop();
        }
    }
}

/// Whether `ty` is a type the walk consults [`Sharing`] at: one that names
/// other types and lies outside any recursion.
pub(super) fn can_share(cx: TyCtx<'_>, ty: Ty) -> bool {
    !cx.recursion.is_member(ty) && cx.descr(&ty).children().next().is_some()
}

/// The text of `root`, with each compound type that occurs in several places
/// bound where that is shorter. A type with no such part is written exactly
/// as a walk without sharing writes it.
pub(super) fn render_shared(walk: &mut impl SharedWalk, root: Ty) -> String {
    *walk.sharing() = Sharing::Count {
        counts: HashMap::default(),
        parents: Vec::new(),
        names: HashMap::default(),
    };
    walk.walk(root);
    let Sharing::Count { counts, names, .. } = std::mem::take(walk.sharing()) else {
        unreachable!("the counting walk counts")
    };
    let occurrences: HashMap<Ty, usize> = counts.into_iter().filter(|(_, places)| *places > 1).collect();
    if occurrences.is_empty() {
        return walk.walk(root);
    }
    *walk.sharing() = Sharing::Write {
        resolved: HashMap::default(),
    };
    let mut bindings: Vec<String> = Vec::new();
    for level in levels(&occurrences, &names) {
        let mut texts: Vec<(String, Ty)> = level.into_iter().map(|ty| (walk.shared_body(ty), ty)).collect();
        texts.sort();
        for (text, ty) in texts {
            let resolution = resolve(&mut bindings, text, occurrences[&ty]);
            let Sharing::Write { resolved } = walk.sharing() else {
                unreachable!("shared types resolve while writing")
            };
            resolved.insert(ty, resolution.into());
        }
    }
    let text = walk.walk(root);
    *walk.sharing() = Sharing::Off;
    if bindings.is_empty() {
        return text;
    }
    format!("let {} in {text}", bindings.join("; "))
}

/// A shared type's resolution: its next name, binding `text` to it, when
/// that is shorter than writing `text` in each of its `places`; else `text`.
fn resolve(bindings: &mut Vec<String>, text: String, places: usize) -> String {
    let name = format!("${}", bindings.len());
    if places * text.len() <= bound_length(&name, text.len(), places, bindings.is_empty()) {
        return text;
    }
    bindings.push(format!("{name} = {text}"));
    name
}

/// The text a type of `body` bytes costs when bound as `name` and named in
/// `places` places: its binding, its separator (or the `let … in` around the
/// first binding), and each place's name.
fn bound_length(name: &str, body: usize, places: usize, first: bool) -> usize {
    let binding = name.len() + " = ".len() + body;
    let separator = if first { "let  in ".len() } else { "; ".len() };
    binding + separator + places * name.len()
}

/// The shared types by level: one above the highest shared type a type's
/// text names, directly or through types that are not shared.
fn levels(occurrences: &HashMap<Ty, usize>, names: &HashMap<Ty, Vec<Ty>>) -> Vec<Vec<Ty>> {
    let mut heights = HashMap::default();
    let mut levels: Vec<Vec<Ty>> = Vec::new();
    for shared in occurrences.keys() {
        let level = height(*shared, occurrences, names, &mut heights);
        if levels.len() <= level {
            levels.resize_with(level + 1, Vec::new);
        }
        levels[level].push(*shared);
    }
    levels
}

/// The number of shared types below `ty` on its longest chain of named
/// types.
fn height(
    ty: Ty,
    occurrences: &HashMap<Ty, usize>,
    names: &HashMap<Ty, Vec<Ty>>,
    heights: &mut HashMap<Ty, usize>,
) -> usize {
    if let Some(height) = heights.get(&ty) {
        return *height;
    }
    let below = names
        .get(&ty)
        .into_iter()
        .flatten()
        .map(|named| height(*named, occurrences, names, heights) + usize::from(occurrences.contains_key(named)))
        .max()
        .unwrap_or(0);
    heights.insert(ty, below);
    below
}
