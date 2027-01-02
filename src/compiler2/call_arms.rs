//! The arms one call gives a callee.
//!
//! A call reaches a callee along several paths, each with its own argument
//! types, and each row of types can be an activation with a body of its own.
//! The value a call sends chooses between those bodies by the tests a running
//! program can make, and a body built for one row may not test what the types
//! already said. So a value may only reach a body whose inputs hold it.
//!
//! [`joined_arms`] makes that so before any body is keyed: rows that no order
//! of tests can keep apart become one arm, whose input is their union.

use crate::runtime_type_predicate::RuntimeTypePredicate;

use super::identity::ActivationKey;
use super::types::{Ty, Types};
use super::world::World;

/// One arm: the rows it was made from and the inputs its body is built for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallArm {
    pub(crate) rows: Vec<usize>,
    pub(crate) inputs: Vec<Ty>,
}

/// One body of a callee: its arm, and its key where its rows already agree on
/// one. An arm joined from several bodies is keyed by its own inputs.
pub(crate) struct CalleeBody {
    pub(crate) arm: CallArm,
    pub(crate) key: Option<ActivationKey>,
}

/// The bodies `rows` give one callee, where `key_of` names the body a row has
/// alone.
pub(crate) fn callee_bodies(
    world: &mut World,
    rows: &[&[Ty]],
    mut key_of: impl FnMut(&mut World, &[Ty]) -> ActivationKey,
) -> Vec<CalleeBody> {
    let mut keyed = Vec::<(ActivationKey, CallArm)>::new();
    for (index, row) in rows.iter().enumerate() {
        let key = key_of(world, row);
        let alone = CallArm {
            rows: vec![index],
            inputs: row.to_vec(),
        };
        match keyed.iter_mut().find(|(standing, _)| *standing == key) {
            Some((_, arm)) => *arm = join(world.types_mut(), &[arm, &alone]),
            None => keyed.push((key, alone)),
        }
    }
    let arms = keyed.iter().map(|(_, arm)| arm.clone()).collect();
    joined_arms(world.types_mut(), arms)
        .into_iter()
        .map(|arm| CalleeBody {
            key: keyed
                .iter()
                .find(|(_, alone)| alone.rows == arm.rows)
                .map(|(key, _)| key.clone()),
            arm,
        })
        .collect()
}

/// The arms `rows` amount to, all of them rows of one callee. What is left is
/// separable: some order of the arms gives every value to an arm that holds it.
fn joined_arms(types: &mut Types, arms: Vec<CallArm>) -> Vec<CallArm> {
    let mut arms = arms;
    loop {
        let classes = inseparable_classes(types, &arms);
        if classes.len() == arms.len() {
            return arms;
        }
        arms = classes
            .into_iter()
            .map(|class| {
                let members = class.into_iter().map(|index| &arms[index]).collect::<Vec<_>>();
                join(types, &members)
            })
            .collect();
    }
}

fn join(types: &mut Types, members: &[&CallArm]) -> CallArm {
    let mut rows = members
        .iter()
        .flat_map(|arm| arm.rows.iter().copied())
        .collect::<Vec<_>>();
    rows.sort_unstable();
    let arity = members[0].inputs.len();
    let inputs = (0..arity)
        .map(|slot| {
            members
                .iter()
                .map(|arm| arm.inputs[slot])
                .reduce(|left, right| hull(types, left, right))
                .expect("a class has a member")
        })
        .collect();
    CallArm { rows, inputs }
}

/// The type of a value that `left` or `right` holds. Where one holds the other
/// it is the answer, so a joined arm is keyed as the wider arm alone is.
fn hull(types: &mut Types, left: Ty, right: Ty) -> Ty {
    if types.is_subtype(&right, &left) {
        left
    } else if types.is_subtype(&left, &right) {
        right
    } else {
        types.union(left, right)
    }
}

/// The classes of arms to join: arms that must each be tested before the
/// other, along any chain, and an arm every value of which an arm that must be
/// tested earlier already takes.
fn inseparable_classes(types: &mut Types, arms: &[CallArm]) -> Vec<Vec<usize>> {
    let count = arms.len();
    let inputs = where_arms_differ(&arms.iter().map(|arm| arm.inputs.as_slice()).collect::<Vec<_>>());
    let questions = questions(types, &inputs);
    let before = must_precede(types, &inputs, &questions);
    let mut reaches = before.clone();
    for via in 0..count {
        let onward = reaches[via].clone();
        for from in reaches.iter_mut().filter(|from| from[via]) {
            from.iter_mut().zip(&onward).for_each(|(to, next)| *to |= next);
        }
    }
    let one_arm = |left: usize, right: usize| {
        (reaches[left][right] && reaches[right][left])
            || (before[left][right] && admits_all(&questions[left], &questions[right]))
            || (before[right][left] && admits_all(&questions[right], &questions[left]))
    };
    let mut class_of = (0..count).collect::<Vec<_>>();
    for left in 0..count {
        for right in left + 1..count {
            if one_arm(left, right) {
                let (kept, gone) = (class_of[left].min(class_of[right]), class_of[left].max(class_of[right]));
                class_of
                    .iter_mut()
                    .filter(|class| **class == gone)
                    .for_each(|class| *class = kept);
            }
        }
    }
    (0..count)
        .filter(|root| class_of[*root] == *root)
        .map(|root| (0..count).filter(|index| class_of[*index] == root).collect())
        .collect()
}

/// `[late][early]`: whether `late` must be tested before `early`, which would
/// take a value only `late` holds.
fn must_precede(types: &mut Types, arms: &[Vec<Ty>], questions: &[Vec<RuntimeTypePredicate>]) -> Vec<Vec<bool>> {
    (0..arms.len())
        .map(|late| {
            (0..arms.len())
                .map(|early| {
                    early != late
                        && takes_a_value_it_does_not_hold(
                            types,
                            &arms[early],
                            &questions[early],
                            &arms[late],
                            &questions[late],
                        )
                })
                .collect()
        })
        .collect()
}

/// The order to test arms in so that every value reaches an arm that holds it.
/// Among arms free to go next the narrowest test goes first, so a wider one
/// does not leave it nothing, and then what the arms say decides. So the order
/// is a fact about the arms and not about how they were found.
pub(crate) fn separating_order(types: &mut Types, arms: &[&[Ty]]) -> Vec<usize> {
    let arms = where_arms_differ(arms);
    let questions = questions(types, &arms);
    let before = must_precede(types, &arms, &questions);
    let strictly_inside = |narrow: usize, wide: usize| {
        admits_all(&questions[wide], &questions[narrow]) && !admits_all(&questions[narrow], &questions[wide])
    };
    let mut waiting = (0..arms.len()).collect::<Vec<_>>();
    waiting.sort_by(|left, right| types.cmp_activation_tys(&arms[*left], &arms[*right]));
    let mut order = Vec::with_capacity(arms.len());
    while !waiting.is_empty() {
        let free = waiting
            .iter()
            .copied()
            .filter(|arm| waiting.iter().all(|other| !before[*other][*arm]))
            .collect::<Vec<_>>();
        let next = free
            .iter()
            .copied()
            .find(|arm| free.iter().all(|other| !strictly_inside(*other, *arm)))
            .expect("arms no order of tests keeps apart were joined before they were keyed");
        waiting.retain(|arm| *arm != next);
        order.push(next);
    }
    order
}

/// Whether `early`, tested first, would take a value that only `late` holds:
/// one value passes both arms' tests, and somewhere a value `late` holds and
/// `early` does not passes `early`'s test.
fn takes_a_value_it_does_not_hold(
    types: &mut Types,
    early: &[Ty],
    early_asks: &[RuntimeTypePredicate],
    late: &[Ty],
    late_asks: &[RuntimeTypePredicate],
) -> bool {
    if early_asks.len() != late_asks.len()
        || early_asks
            .iter()
            .zip(late_asks)
            .any(|(early, late)| early != late && !early.overlaps(late))
    {
        return false;
    }
    (0..early_asks.len()).any(|slot| {
        let (held, sent) = (early[slot], late[slot]);
        if types.is_subtype(&sent, &held) {
            return false;
        }
        let (held, sent) = (types.held_values(held), types.held_values(sent));
        let unnamed = types.difference(sent, held);
        types.runtime_type_question(unnamed).overlaps(&early_asks[slot])
    })
}

fn admits_all(wide: &[RuntimeTypePredicate], narrow: &[RuntimeTypePredicate]) -> bool {
    wide.len() == narrow.len() && narrow.iter().zip(wide).all(|(narrow, wide)| narrow.contained_in(wide))
}

/// Each arm's inputs in the slots where the arms say different things. A slot
/// they all agree on tells none of them apart, so no test is asked there, and a
/// lone arm is asked nothing.
fn where_arms_differ(arms: &[&[Ty]]) -> Vec<Vec<Ty>> {
    let widest = arms.iter().map(|arm| arm.len()).max().unwrap_or(0);
    let differing = (0..widest)
        .filter(|slot| arms.iter().any(|arm| arm.get(*slot) != arms[0].get(*slot)))
        .collect::<Vec<_>>();
    arms.iter()
        .map(|arm| differing.iter().filter_map(|slot| arm.get(*slot).copied()).collect())
        .collect()
}

fn questions(types: &mut Types, arms: &[Vec<Ty>]) -> Vec<Vec<RuntimeTypePredicate>> {
    arms.iter()
        .map(|inputs| inputs.iter().map(|ty| types.runtime_type_question(*ty)).collect())
        .collect()
}

/// The order a call's rows, and a callable's surfaces, are found in. No program
/// states it, so nothing may turn on it. A test finds them in another order.
#[cfg(test)]
pub(crate) mod arrival {
    use std::cell::Cell;

    thread_local! {
        static SEED: Cell<Option<u64>> = const { Cell::new(None) };
        static MOVED: Cell<usize> = const { Cell::new(0) };
    }

    /// Runs `compile` with every arrival shuffled by `seed`, and answers how
    /// many arrivals of several items that moved.
    pub(crate) fn shuffled_by<R>(seed: u64, compile: impl FnOnce() -> R) -> (R, usize) {
        struct Settled;
        impl Drop for Settled {
            fn drop(&mut self) {
                SEED.set(None);
            }
        }
        SEED.set(Some(seed));
        MOVED.set(0);
        let _settled = Settled;
        (compile(), MOVED.get())
    }

    /// One seed gives one length one order, so a job that runs again finds the
    /// same rows in the same order.
    pub(crate) fn shuffle<T>(items: &mut [T]) {
        let Some(seed) = SEED.get().filter(|_| items.len() > 1) else {
            return;
        };
        let mut state = seed;
        let mut next = |below: usize| {
            state = state
                .wrapping_mul(0x5851_F42D_4C95_7F2D)
                .wrapping_add(0x1405_7B7E_F767_814F);
            (state >> 33) as usize % below
        };
        // Each item lands on a place that is not its own.
        for last in (1..items.len()).rev() {
            items.swap(last, next(last));
        }
        MOVED.set(MOVED.get() + 1);
    }
}

#[cfg(test)]
#[path = "call_arms_test.rs"]
mod call_arms_test;
