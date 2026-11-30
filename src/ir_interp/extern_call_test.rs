use super::{PairFF, PairFI, PairIF, PairII};
use std::mem::{align_of, size_of};

#[test]
fn c_scalar_pair_carriers_are_two_eight_byte_fields() {
    for (name, size, align) in [
        ("word/word", size_of::<PairII>(), align_of::<PairII>()),
        ("word/float", size_of::<PairIF>(), align_of::<PairIF>()),
        ("float/word", size_of::<PairFI>(), align_of::<PairFI>()),
        ("float/float", size_of::<PairFF>(), align_of::<PairFF>()),
    ] {
        assert_eq!(size, 16, "{name} C carrier size");
        assert_eq!(align, 8, "{name} C carrier alignment");
    }
}

mod stored_return {
    use super::super::*;
    use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};
    use fz_runtime::counting::Counting;

    fn scalar_boxes(runtime: &IrInterpRuntime) -> u64 {
        let process = unsafe { &*runtime.cur_proc() };
        process.node.alloc_stats().scalar_box.allocs
    }

    /// The interpreter's answer to the call of a `stored_value` extern, and
    /// how many scalar boxes the call made on the running process.
    fn call_stored(runtime: &mut IrInterpRuntime, symbol: &str, word: i64) -> (AnyValue, u64) {
        let before = scalar_boxes(runtime);
        let answered = call_fixed_extern(
            runtime,
            FixedExtern {
                abi: ExternAbi::C,
                symbol,
                params: &[ExternTy::I64],
                ret: &ExternReturn::Scalar(ExternTy::StoredValue),
            },
            &[AnyValue::Int(word)],
        )
        .expect("a stored_value extern is callable");
        let ExternCallValue::Scalar(value) = answered else {
            panic!("a stored_value extern answers a value, not {answered:?}");
        };
        (value, scalar_boxes(runtime) - before)
    }

    /// An extern declared `:: stored_value` answers its word and kind as the
    /// value they spell, and the interpreter builds no box for a number on the
    /// way: no ref word exists between the callee's two registers and the
    /// value.
    #[test]
    fn a_stored_value_result_is_the_value_its_word_and_kind_spell_with_no_box() {
        let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
        runtime.current_proc = runtime.process_ptr(1).unwrap();

        let (int, boxes) = call_stored(&mut runtime, "_test_stored_int", 7);
        assert!(matches!(int, AnyValue::Int(7)), "an integer: {int:?}");
        assert_eq!(boxes, 0, "an integer is not boxed");

        let (float, boxes) = call_stored(&mut runtime, "_test_stored_float", 3);
        assert!(matches!(float, AnyValue::Float(f) if f == 3.0), "a float: {float:?}");
        assert_eq!(boxes, 0, "a float is not boxed");

        let (atom, boxes) = call_stored(&mut runtime, "_test_stored_atom", 0);
        assert!(
            matches!(atom, AnyValue::Atom(id) if id == fz_runtime::any_value::TRUE_ATOM_ID),
            "an atom: {atom:?}"
        );
        assert_eq!(boxes, 0, "an atom is not boxed");

        let (pid, boxes) = call_stored(&mut runtime, "_test_stored_pid", 0xabc);
        assert!(
            matches!(pid, AnyValue::Opaque(fz_runtime::any_value::ValueKind::PID, 0xabc)),
            "a pid: {pid:?}"
        );
        assert_eq!(boxes, 0, "a pid word is not boxed");
    }

    /// A cursor is two words going in; it has no meaning as a result, so the
    /// refusal stays and names the type.
    #[test]
    fn a_binary_cursor_result_is_still_refused() {
        let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
        runtime.current_proc = runtime.process_ptr(1).unwrap();
        let refused = call_fixed_extern(
            &mut runtime,
            FixedExtern {
                abi: ExternAbi::C,
                symbol: "_test_stored_int",
                params: &[ExternTy::I64],
                ret: &ExternReturn::Scalar(ExternTy::BinaryCursor),
            },
            &[AnyValue::Int(1)],
        )
        .expect_err("a cursor is parameter-only");
        assert!(
            refused.contains("`binary_cursor` stands only as a parameter"),
            "{refused}"
        );
    }

    /// A variadic call carries one result word, so a variadic declaration that
    /// answers a `stored_value` is refused by name, as a float result is,
    /// before any symbol is looked up.
    #[test]
    fn a_variadic_stored_value_result_is_refused() {
        let mut runtime = IrInterpRuntime::fresh_with_atoms(Vec::new(), Counting::MEMORY);
        runtime.current_proc = runtime.process_ptr(1).unwrap();
        let signature = crate::compiler2::LoweredExtern {
            abi: ExternAbi::C,
            symbol: "_test_stored_int".to_string(),
            params: vec![ExternTy::I64],
            variadic: true,
            ret: ExternReturn::Scalar(ExternTy::StoredValue),
            raises: None,
        };
        let refused = call_variadic_extern(&mut runtime, &signature, Some(&[ExternTy::I64]), &[AnyValue::Int(1)])
            .expect_err("a variadic call has one result word");
        assert!(
            refused.contains("returns `stored_value`, two words, which the generated variadic call does not carry"),
            "{refused}"
        );
    }
}
