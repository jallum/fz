use super::*;
use crate::kernel::Types;

/// A closure's surface names each argument and its result with a variable of
/// its own, however many arguments it takes up to the language's 255. Sharing
/// one would make the result read as that argument's type. A 64-argument
/// closure is where the argument slots used to run into the result's.
#[test]
fn the_last_argument_of_a_255_argument_closure_is_not_its_return() {
    let owner = ClosureTarget(3);
    let ret = closure_ret_var_id(owner);
    for arity in [1, 63, 64, 65, 255] {
        let last = closure_var_id(owner, arity - 1);
        assert_ne!(last, ret, "argument {} of a {arity}-argument closure", arity - 1);
    }
}

/// Every slot decodes back to the owner and the position that made it.
#[test]
fn a_surface_var_decodes_to_the_slot_that_made_it() {
    let owner = ClosureTarget(5);
    for position in [0, 63, 64, 254] {
        assert_eq!(
            decode_closure_surface_var(closure_var_id(owner, position)),
            Some((owner, ClosureSurfacePos::Arg(position as u32)))
        );
    }
    assert_eq!(
        decode_closure_surface_var(closure_ret_var_id(owner)),
        Some((owner, ClosureSurfacePos::Ret))
    );
}

/// The surface the kernel builds for a closure literal carries those vars, so
/// the literal's type keeps its last argument apart from its result.
#[test]
fn a_64_argument_closure_literal_keeps_its_last_argument_apart_from_its_result() {
    let mut t = Types::new();
    let lit = t.fn_ref_lit(ClosureTarget(7), 64);
    let sig = &t.descr(&lit).funcs[0].pos[0];
    assert_ne!(sig.args[63], sig.ret);
}
