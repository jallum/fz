//! What the compiler emits to push and to resume a continuation frame: each
//! captured value is one store when the frame is built and one load when it
//! is resumed, and no kind byte is written or read. The program walks a
//! binary byte by byte and adds a call's result to a running total, so `walk`
//! keeps three values (the rest of the binary, the byte and the total) across
//! the call to `f`.

use std::fs::{read_to_string, write};
use std::process::Command;
mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

const WALK: &str = r#"defmodule P do
  def f(c, 0), do: c
  def f(c, k), do: f(c, k - 1)
  def walk(<<c, r::binary>>, acc), do: walk(r, acc + f(c, 1))
  def walk(<<>>, acc), do: acc
  def main([n]), do: IO.puts(walk(:binary.copy("a", String.to_integer(n)), 0))
end
P.main(System.argv())
"#;

/// The CLIF of the function `name`, as the dump prints it: from its
/// `; fn <name> (` heading to the next one.
fn function_clif<'a>(dump: &'a str, name: &str) -> &'a str {
    let heading = format!("; fn {name} (");
    let start = dump
        .find(&heading)
        .unwrap_or_else(|| panic!("the dump holds no function {name}"));
    let body = &dump[start + heading.len()..];
    &body[..body.find("\n; fn ").unwrap_or(body.len())]
}

/// The instructions of `clif` that access memory at `offset` from a base,
/// with the opcode `opcode`.
fn accesses(clif: &str, opcode: &str, offset: u32) -> usize {
    let suffix = format!("+{offset}");
    clif.lines()
        .map(str::trim)
        .filter(|line| {
            line.contains(opcode)
                && line
                    .split(';')
                    .next()
                    .is_some_and(|code| code.trim_end().ends_with(&suffix))
        })
        .count()
}

fn frame_dump() -> String {
    let source = ScratchPath::new("continuation_frame_walk", ".fz");
    let clif = ScratchPath::new("continuation_frame_walk", ".clif");
    write(&source, WALK).expect("write the program");
    let status = Command::new(FZ2_BIN)
        .arg("run")
        .arg("--dump")
        .arg(format!("clif={}", clif.display()))
        .arg(&*source)
        .arg("3")
        .output()
        .expect("run fz2");
    assert!(
        status.status.success(),
        "fz2 run failed: {}",
        String::from_utf8_lossy(&status.stderr)
    );
    read_to_string(&clif).expect("the clif dump")
}

fn function_named(dump: &str, prefix: &str) -> String {
    let heading = dump
        .lines()
        .find_map(|line| {
            let name = line.strip_prefix("; fn ")?.split(" (").next()?;
            (name.starts_with(prefix)
                && name[prefix.len()..].chars().next().is_some_and(|c| c.is_ascii_digit())
                && !name.contains("__resume"))
            .then_some(name)
        })
        .unwrap_or_else(|| panic!("the dump holds no function {prefix}"));
    function_clif(dump, heading).to_string()
}

/// `walk` builds its continuation with a store for the outer continuation and
/// one for each of the three values it keeps, at the slots' own offsets, and
/// writes no byte.
#[test]
fn walk_pushes_each_value_it_keeps_with_one_store_and_no_kind_byte() {
    let dump = frame_dump();
    let walk = function_named(&dump, "walk__e");
    for slot in [16, 24, 32, 40] {
        assert_eq!(
            accesses(&walk, "store.i64", slot),
            1,
            "one store for the slot at +{slot}:\n{walk}"
        );
    }
    assert!(!walk.contains("istore8"), "no kind byte is stored:\n{walk}");
}

/// The resume of `walk` loads the outer continuation and each of the three
/// values once, and reads no byte of the frame.
#[test]
fn the_resume_of_walk_loads_each_value_once_and_no_kind_byte() {
    let dump = frame_dump();
    let name = dump
        .lines()
        .find_map(|line| {
            let name = line.strip_prefix("; fn ")?.split(" (").next()?;
            (name.starts_with("walk__e") && name.ends_with("__resume_1")).then_some(name)
        })
        .expect("the dump holds walk's resume");
    let resume = function_clif(&dump, name);
    for slot in [16, 24, 32, 40] {
        assert_eq!(
            accesses(resume, "load.i64", slot),
            1,
            "one load for the slot at +{slot}:\n{resume}"
        );
    }
    let unwinding_flag = format!("+{}", fz_runtime::process_abi::PROCESS_UNWINDING_OFFSET);
    let byte_loads = resume
        .lines()
        .filter(|line| line.contains("uload8") && !line.contains(&unwinding_flag));
    assert_eq!(
        byte_loads.count(),
        0,
        "no kind byte is loaded; the one byte read is the process's unwinding flag at {unwinding_flag}:\n{resume}"
    );
}
