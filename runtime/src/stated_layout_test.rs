use std::mem::offset_of;

stated_layout! {
    /// A byte, then a word, then two wide members: the order rustc would not
    /// choose, since it sorts the byte last.
    struct Stated {
        flag: u8,
        word: u64,
        wide: [u64; 2],
        wider: [u64; 3],
    }
}

/// Intent: a struct declared through `stated_layout!` has its members in
/// memory in the order written, each at the first offset its alignment allows.
#[test]
fn a_stated_struct_is_laid_out_in_the_order_written() {
    assert_eq!(
        (
            offset_of!(Stated, flag),
            offset_of!(Stated, word),
            offset_of!(Stated, wide),
            offset_of!(Stated, wider)
        ),
        (0, 8, 16, 32)
    );
}
