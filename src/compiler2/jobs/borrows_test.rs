use crate::compiler2::artifact::BackendBody;
use crate::compiler2::artifact::BackendTail;
use crate::compiler2::drive_harness::{Drive, Settled, module_function_id};
use crate::compiler2::dump::DumpStage;
use crate::fz_ir::OwnershipMode::{self, Share, Transfer};

/// The ownership the backend program gives the arguments of every call from
/// `walk/3` to `callee`, as one list of modes per call.
fn modes_at_calls(source: &str, callee: impl Fn(&Settled) -> crate::compiler2::FunctionId) -> Vec<Vec<OwnershipMode>> {
    let settled = Drive::source("borrows.fz", source).dump_stage(DumpStage::Backend);
    let program = settled.backend_program();
    let walk = settled.function("walk", 3);
    let callee = callee(&settled);
    let mut modes = Vec::new();
    for executable in program.executables().iter() {
        if executable.key.activation.function != walk {
            continue;
        }
        let BackendBody::Clauses { entries, .. } = &executable.body else {
            continue;
        };
        for entry in entries {
            let BackendTail::DirectCall { target, args, .. } = &entry.tail else {
                continue;
            };
            let reaches_callee = target
                .local_callees()
                .iter()
                .any(|key| key.activation.function == callee);
            if reaches_callee {
                modes.push(args.iter().map(|arg| arg.ownership).collect());
            }
        }
    }
    assert!(!modes.is_empty(), "walk calls the callee: {source}");
    modes
}

/// `walk` keeps `m` for the next iteration and hands it to `probe`, so the
/// call is marked unless `probe` is shown to only read it.
fn walk_probing(probe: &str, argument: &str) -> String {
    format!(
        "def walk(0, _m, s), do: s\n\
         def walk(n, m, s), do: walk(n - 1, m, probe(m))\n\
         def keep(x), do: x\n\
         {probe}\n\
         def unknown(), do: if String.to_integer(\"1\") == 1, do: %{{a: 1}}, else: 7\n\
         def main(), do: walk(3, {argument}, 0)\n"
    )
}

fn modes_handed_to_probe(probe: &str, argument: &str) -> Vec<Vec<OwnershipMode>> {
    modes_at_calls(&walk_probing(probe, argument), |settled| settled.function("probe", 1))
}

fn every_call_is(modes: Vec<Vec<OwnershipMode>>, expected: OwnershipMode) -> bool {
    modes.iter().all(|call| call == &[expected])
}

#[test]
fn a_parameter_that_only_reaches_an_extern_is_not_marked() {
    let modes = modes_handed_to_probe("def probe(m), do: map_size(m)", "%{a: 1}");
    assert!(every_call_is(modes.clone(), Transfer), "a read-only callee: {modes:?}");
}

#[test]
fn a_parameter_the_callee_returns_stays_marked() {
    let modes = modes_handed_to_probe("def probe(m), do: m", "%{a: 1}");
    assert!(every_call_is(modes.clone(), Share), "returned: {modes:?}");
}

#[test]
fn a_parameter_the_callee_stores_stays_marked() {
    let modes = modes_handed_to_probe("def probe(m), do: {m, 1}", "%{a: 1}");
    assert!(every_call_is(modes.clone(), Share), "stored in a tuple: {modes:?}");
}

#[test]
fn a_parameter_a_head_pattern_binds_a_part_of_stays_marked() {
    let modes = modes_handed_to_probe("def probe(%{a: a}), do: a", "%{a: 1}");
    assert!(
        every_call_is(modes.clone(), Share),
        "bound by a head pattern: {modes:?}"
    );
}

#[test]
fn a_parameter_a_raise_may_name_stays_marked() {
    let modes = modes_handed_to_probe("def probe(m), do: map_size(m)", "unknown()");
    assert!(
        every_call_is(modes.clone(), Share),
        "the BadMapError clause stores it: {modes:?}"
    );
}

#[test]
fn a_parameter_is_borrowed_only_when_every_callee_position_it_reaches_is() {
    let both = modes_handed_to_probe("def probe(m), do: map_size(m) + map_size(m)", "%{a: 1}");
    assert!(every_call_is(both.clone(), Transfer), "two reads: {both:?}");
    let one_keeps = modes_handed_to_probe("def probe(m), do: map_size(m) + map_size(keep(m))", "%{a: 1}");
    assert!(
        every_call_is(one_keeps.clone(), Share),
        "one callee returns it: {one_keeps:?}"
    );
}

#[test]
fn a_parameter_handed_around_its_own_recursive_group_is_not_borrowed() {
    let own = modes_handed_to_probe(
        "def probe(m), do: spin(2, m)\n\
         def spin(0, m), do: map_size(m)\n\
         def spin(n, m), do: spin(n - 1, m)",
        "%{a: 1}",
    );
    assert!(every_call_is(own.clone(), Share), "self-recursive: {own:?}");
    let mutual = modes_handed_to_probe(
        "def probe(m), do: ping(2, m)\n\
         def ping(0, m), do: map_size(m)\n\
         def ping(n, m), do: pong(n - 1, m)\n\
         def pong(n, m), do: ping(n, m)",
        "%{a: 1}",
    );
    assert!(every_call_is(mutual.clone(), Share), "mutually recursive: {mutual:?}");
}

fn kernel_map_size(settled: &Settled) -> crate::compiler2::FunctionId {
    module_function_id(settled.functions(), "Kernel", "map_size", 1)
}

fn walking_map_size(argument: &str) -> String {
    format!(
        "def walk(0, _m, s), do: s\n\
         def walk(n, m, s), do: walk(n - 1, m, s + map_size(m))\n\
         def unknown(), do: if String.to_integer(\"1\") == 1, do: %{{a: 1}}, else: 7\n\
         def main(), do: walk(3, {argument}, 0)\n"
    )
}

#[test]
fn kernel_map_size_keyed_by_map_borrows_its_parameter_and_keyed_by_any_does_not() {
    let by_map = modes_at_calls(&walking_map_size("%{a: 1}"), kernel_map_size);
    assert!(
        every_call_is(by_map.clone(), Transfer),
        "map keeps only the reading clause: {by_map:?}"
    );
    let by_any = modes_at_calls(&walking_map_size("unknown()"), kernel_map_size);
    assert!(
        every_call_is(by_any.clone(), Share),
        "any keeps the clause that raises with it: {by_any:?}"
    );
}

/// `walk` keeps both `m` and `s` for the next iteration (`next` is the state
/// it carries over, built from `r`, the probe's result, and `s`) and hands them
/// to `probe(s, m)`: each is marked unless `probe` is shown to only read it.
fn modes_handed_to_two_parameter_probe(probe: &str, state: &str, next: &str) -> Vec<OwnershipMode> {
    let source = format!(
        "def walk(0, _m, s), do: s\n\
         def walk(n, m, s) do\n\
           r = probe(s, m)\n\
           walk(n - 1, m, {next})\n\
         end\n\
         {probe}\n\
         def main(), do: walk(3, %{{a: 1}}, {state})\n"
    );
    let modes = modes_at_calls(&source, |settled| settled.function("probe", 2));
    assert!(
        modes.iter().all(|call| call == &modes[0]),
        "one mode per position: {modes:?}"
    );
    modes[0].clone()
}

#[test]
fn a_head_that_destructures_one_argument_leaves_the_other_borrowed() {
    let modes = modes_handed_to_two_parameter_probe("def probe({a, _}, m), do: a + map_size(m)", "{1, 2}", "{r, s}");
    assert_eq!(modes, [Share, Transfer], "destructured, then read");
}

#[test]
fn a_head_that_binds_an_argument_whole_leaves_it_judged_by_its_uses() {
    let read = modes_handed_to_two_parameter_probe(
        "def probe(s, m), do: map_size(s) + map_size(m)",
        "%{b: 2}",
        "Map.put(s, :r, r)",
    );
    assert_eq!(read, [Transfer, Transfer], "both bound whole and only read");
    let returned =
        modes_handed_to_two_parameter_probe("def probe(s, m), do: {s, map_size(m)}", "%{b: 2}", "Map.put(s, :r, r)");
    assert_eq!(returned, [Share, Transfer], "a whole binding that is returned escapes");
}

#[test]
fn a_head_that_only_tests_an_argument_leaves_the_others_borrowed() {
    let modes = modes_handed_to_two_parameter_probe(
        "def probe(1, m), do: map_size(m)\n\
         def probe(_, m), do: map_size(m) + 1",
        "1",
        "r",
    );
    assert_eq!(modes, [Transfer, Transfer], "a literal head binds no part of anything");
}

#[test]
fn a_list_head_escapes_its_argument_and_not_the_one_passed_to_an_extern() {
    let modes = modes_handed_to_two_parameter_probe("def probe([h | _], m), do: h + map_size(m)", "[1, 2]", "[r | s]");
    assert_eq!(modes, [Share, Transfer], "cons head, then extern read");
}
