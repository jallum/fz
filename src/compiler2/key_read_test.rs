//! A read of one literal key on a base that is one known struct is answered
//! from the type. Fixture 2142 reads a `%Pt3{}`-typed parameter, and its
//! `loop` function reads only keys the struct holds.

use super::{KeyRead, key_read};
use crate::compiler2::Ty;
use crate::compiler2::drive_harness::{Drive, Settled};
use crate::compiler2::dump::DumpStage;
use crate::compiler2::types::MapKey;
use crate::fz_ir::Prim;

const FIXTURE: u32 = 2142;

fn pt3_ty(settled: &mut Settled) -> Ty {
    let types = settled.compiler_mut().types_mut_for_test();
    let int = types.int();
    let name = fz_runtime::module_name::ModuleName::from_atom_name("Elixir.Pt3").expect("a module atom");
    types.struct_map(
        &name,
        &[
            (MapKey::Atom("a".into()), int),
            (MapKey::Atom("b".into()), int),
            (MapKey::Atom("c".into()), int),
        ],
    )
}

#[test]
fn a_field_of_one_known_struct_is_its_slot() {
    let mut settled = Drive::fixture(FIXTURE).settle();
    let ty = pt3_ty(&mut settled);
    let KeyRead::Slot { slot, .. } = key_read(settled.world(), &ty, "b") else {
        panic!("b is a field of Pt3");
    };
    assert_eq!(slot, 1, "b is the second field Pt3 declares");
}

#[test]
fn the_struct_key_of_one_known_struct_is_its_module() {
    let mut settled = Drive::fixture(FIXTURE).settle();
    let ty = pt3_ty(&mut settled);
    assert!(matches!(
        key_read(settled.world(), &ty, "__struct__"),
        KeyRead::Module(_)
    ));
}

#[test]
fn a_key_the_schema_lacks_is_read_at_run_time_because_a_map_naming_the_struct_may_have_grown_it() {
    let mut settled = Drive::fixture(FIXTURE).settle();
    let ty = pt3_ty(&mut settled);
    assert_eq!(
        key_read(settled.world(), &ty, "z"),
        KeyRead::Runtime,
        "a value of the type may have grown z"
    );
}

#[test]
fn a_base_that_is_not_one_struct_is_read_at_run_time() {
    let mut settled = Drive::fixture(FIXTURE).settle();
    let any = settled.compiler_mut().types_mut_for_test().any();
    assert_eq!(key_read(settled.world(), &any, "b"), KeyRead::Runtime);
}

/// The IR prims of every lowered function whose name contains `needle`.
fn prims_of(program: &crate::compiler2::artifact::NativeProgram, needle: &str) -> Vec<Prim> {
    program
        .module
        .fns
        .iter()
        .filter(|function| function.name.contains(needle))
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.stmts)
        .map(|stmt| stmt.prim().clone())
        .collect()
}

#[test]
fn every_read_of_a_held_key_on_a_known_struct_is_a_slot_read_with_no_map_call() {
    let settled = Drive::fixture(FIXTURE).dump_stage(DumpStage::Native);
    let program = settled.native_program();
    let prims = prims_of(&program, "loop");
    assert!(!prims.is_empty(), "the fixture's `loop` lowers to IR");
    let count = |matches: fn(&Prim) -> bool| prims.iter().filter(|prim| matches(prim)).count();
    assert_eq!(count(|p| matches!(p, Prim::MatcherMapGet(..))), 0, "no presence read");
    assert_eq!(count(|p| matches!(p, Prim::MapGet(..))), 0, "no map read");
    assert_eq!(count(|p| matches!(p, Prim::StructField(..))), 0, "no named field read");
    assert!(
        count(|p| matches!(p, Prim::StructSlot { .. })) >= 4,
        "a, b (twice) and c are slot reads"
    );
}

const PLAIN_FIXTURE: u32 = 2143;

fn plain_map_ty(settled: &mut Settled, with_b: bool) -> Ty {
    let types = settled.compiler_mut().types_mut_for_test();
    let int = types.int();
    let fields = [(MapKey::Atom("a".into()), int), (MapKey::Atom("b".into()), int)];
    let literal = types.map(&fields[..if with_b { 2 } else { 1 }]);
    let plain = types.plain_map();
    types.intersect(literal, plain)
}

#[test]
fn a_key_of_a_map_that_names_no_module_is_scanned_for() {
    let mut settled = Drive::fixture(PLAIN_FIXTURE).settle();
    for with_b in [true, false] {
        let ty = plain_map_ty(&mut settled, with_b);
        assert_eq!(
            key_read(settled.world(), &ty, "b"),
            KeyRead::Scan,
            "b is scanned for whether or not the type says it is held"
        );
    }
}

#[test]
fn the_struct_key_of_a_map_that_names_no_module_is_read_at_run_time() {
    let mut settled = Drive::fixture(PLAIN_FIXTURE).settle();
    let ty = plain_map_ty(&mut settled, true);
    assert_eq!(key_read(settled.world(), &ty, "__struct__"), KeyRead::Runtime);
}

#[test]
fn a_map_that_may_be_a_struct_is_read_at_run_time() {
    let mut settled = Drive::fixture(PLAIN_FIXTURE).settle();
    let types = settled.compiler_mut().types_mut_for_test();
    let any_map = types.map_top();
    assert_eq!(key_read(settled.world(), &any_map, "b"), KeyRead::Runtime);
}

#[test]
fn every_field_read_of_a_plain_map_is_a_key_match_found_by_the_inline_scan() {
    let settled = Drive::fixture(PLAIN_FIXTURE).dump_stage(DumpStage::Native);
    let program = settled.native_program();
    let prims = prims_of(&program, "loop");
    assert!(!prims.is_empty(), "the fixture's loops lower to IR");
    let count = |matches: fn(&Prim) -> bool| prims.iter().filter(|prim| matches(prim)).count();
    assert_eq!(count(|p| matches!(p, Prim::StructField(..))), 0, "no named field read");
    assert_eq!(count(|p| matches!(p, Prim::MapField(..))), 0, "no read by name");
    assert!(
        count(|p| matches!(p, Prim::MapGet(..))) >= 2,
        "m.b and Map.get(m, :b) are each one keyed read"
    );
}
