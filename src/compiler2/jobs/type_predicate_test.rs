use super::super::drive_harness::{Drive, try_module_function_id};

/// A guard that calls a type predicate asks its type directly, so the callee is
/// published as a guard callee and its definition is never demanded.
#[test]
fn a_guard_on_a_kernel_type_predicate_publishes_it_without_defining_it() {
    let settled = Drive::fixture(615).settle();

    let is_integer = try_module_function_id(settled.functions(), "Kernel", "is_integer", 1)
        .expect("a guard names Kernel.is_integer");
    assert!(
        settled.world().has_guard_callee(is_integer),
        "the predicate is published as a guard callee"
    );
    assert!(
        settled.world().function_defined_revision(is_integer).is_none(),
        "nothing in the program calls it as a function, so it is never defined"
    );
}

/// A user's function is read the same way: its clause specs, not its
/// definition, are what a guard needs.
#[test]
fn a_user_function_written_as_clause_specs_is_published_as_a_guard_callee() {
    let settled = Drive::fixture(2241).settle();

    let numeric = settled.function("numeric", 1);
    assert!(settled.world().has_guard_callee(numeric));
}
