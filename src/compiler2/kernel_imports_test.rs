use super::kernel_imports::{KERNEL_IMPORTS, kernel_import_arities};

#[test]
fn the_table_is_sorted_by_name_and_each_name_lists_ascending_arities() {
    assert!(KERNEL_IMPORTS.windows(2).all(|pair| pair[0].0 < pair[1].0));
    assert!(
        KERNEL_IMPORTS
            .iter()
            .all(|(_, arities)| arities.windows(2).all(|pair| pair[0] < pair[1]))
    );
}

#[test]
fn a_name_lists_every_arity_kernel_imports_it_at() {
    assert_eq!(kernel_import_arities("+"), &[1, 2]);
    assert_eq!(kernel_import_arities("is_integer"), &[1]);
    assert_eq!(kernel_import_arities("not_a_kernel_name"), &[] as &[usize]);
}
