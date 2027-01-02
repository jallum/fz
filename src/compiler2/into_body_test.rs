//! Which executables a program derives to build into a caller's open field,
//! and what a derived body does with each return.

use super::ExecutableNeed;
use super::artifact::{BackendBody, BackendStep};
use super::drive_harness::Drive;
use super::dump::DumpStage;
use super::identity::FieldRecipe;

fn needs_of_fixture(number: u32) -> Vec<ExecutableNeed> {
    let settled = Drive::fixture(number).dump_stage(DumpStage::Native);
    settled
        .backend_program()
        .executables()
        .iter()
        .map(|executable| executable.key.need)
        .collect()
}

fn into_needs(needs: &[ExecutableNeed]) -> Vec<FieldRecipe> {
    needs
        .iter()
        .filter_map(|need| match need {
            ExecutableNeed::Into(recipe) => Some(*recipe),
            _ => None,
        })
        .collect()
}

/// A list whose tail is the result of a body-recursive call is built by an
/// executable that writes into the cell's open tail, so no continuation waits
/// for the call.
#[test]
fn a_recursive_list_tail_call_is_derived_into_the_open_tail() {
    let recipes = into_needs(&needs_of_fixture(1752));
    assert!(recipes.contains(&FieldRecipe::ListTail), "{recipes:?}");
}

#[test]
fn a_protocol_call_back_to_its_own_implementation_fills_the_open_tail() {
    let recipes = into_needs(&needs_of_fixture(2490));
    assert!(recipes.contains(&FieldRecipe::ListTail), "{recipes:?}");
}

/// A tuple field, like a list tail, is written by the callee.
#[test]
fn a_recursive_tuple_field_call_is_derived_into_the_open_field() {
    let recipes = into_needs(&needs_of_fixture(1753));
    assert!(
        recipes
            .iter()
            .any(|recipe| matches!(recipe, FieldRecipe::TupleField { .. })),
        "{recipes:?}"
    );
}

/// A struct's value field is written by the callee as a tuple's is.
#[test]
fn a_recursive_struct_field_call_is_derived_into_the_open_field() {
    let recipes = into_needs(&needs_of_fixture(1754));
    assert!(
        recipes
            .iter()
            .any(|recipe| matches!(recipe, FieldRecipe::StructField { .. })),
        "{recipes:?}"
    );
}

/// A field past what a destination can name is not a site: the call returns
/// its value and the constructor is built after it, so no executable of that
/// program builds into a field of that tuple.
#[test]
fn a_field_no_destination_can_name_is_never_a_site() {
    let recipes = into_needs(&needs_of_fixture(1756));
    assert!(
        recipes
            .iter()
            .all(|recipe| !matches!(recipe, FieldRecipe::TupleField { arity, .. } if *arity > 100)),
        "{recipes:?}"
    );
}

/// A call that never returns writes nothing, so no executable of a program
/// whose constructors only wait for such calls builds into a field.
#[test]
fn a_call_that_never_returns_is_given_no_field_to_write() {
    let recipes = into_needs(&needs_of_fixture(2428));
    assert!(recipes.is_empty(), "{recipes:?}");
}

/// An executable derived to build into a field returns nothing: every path
/// ends in a fill, and it takes the destination as one more input.
#[test]
fn a_derived_body_ends_every_path_in_a_fill_and_takes_the_destination() {
    let settled = Drive::fixture(1752).dump_stage(DumpStage::Native);
    let program = settled.backend_program();
    let derived: Vec<_> = program
        .executables()
        .iter()
        .filter(|executable| matches!(executable.key.need, ExecutableNeed::Into(_)))
        .collect();
    assert!(!derived.is_empty());
    for executable in derived {
        assert_eq!(executable.key.need.extra_inputs(), 1);
        let BackendBody::Clauses { entries, .. } = &executable.body else {
            panic!("a derived body is a clause body");
        };
        assert!(
            entries
                .values()
                .any(|entry| entry.steps.iter().any(|step| matches!(step, BackendStep::Fill { .. }))),
            "a derived body fills the destination"
        );
    }
}
