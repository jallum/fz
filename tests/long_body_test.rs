//! A body's length costs the compiler heap, not its own stack: each walk
//! over a body's chain of continuations runs at a depth that does not grow
//! with the body, so long bodies compile on the stack the process starts
//! with. Both tests drive `interp`: the analysis and lowering every door
//! shares, then the interpreter.

use std::ffi::OsStr;
use std::fs::write;
use std::process::Command;
mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

/// `def f(x)` whose body is `steps`, then `x`; `main` prints `f(0)`.
fn interp_body(name: &str, steps: String) -> String {
    let source = ScratchPath::new(name, ".fz");
    write(
        &source,
        format!("def f(x) do\n{steps}    x\nend\ndef main(), do: IO.inspect(f(0))\n"),
    )
    .expect("write the long body");
    let out = Command::new(FZ2_BIN)
        .args([OsStr::new("interp"), source.as_os_str()])
        .output()
        .expect("invoke fz2 binary");
    assert!(
        out.status.success(),
        "interp of {name}: {:?}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Each call's return continues the body: ten thousand of them in a row.
#[test]
fn a_body_of_ten_thousand_calls_in_a_row_compiles_on_the_stack_it_starts_with() {
    let calls = 10_000;
    let steps = (1..=calls).map(|i| format!("    x = x + {i}\n")).collect::<String>();
    assert_eq!(
        interp_body("long_call_chain", steps),
        format!("{}\n", calls * (calls + 1) / 2)
    );
}

/// Each `if`'s arms join and the join continues the body, so every later
/// statement sits inside the arms of every earlier `if`. From the third `if`
/// on, `x` is always past the bound, so each adds one.
#[test]
fn a_body_of_two_thousand_ifs_in_a_row_compiles_on_the_stack_it_starts_with() {
    let ifs = 2_000;
    let steps = (1..=ifs)
        .map(|i| format!("    x = if x > {i}, do: x + 1, else: x + 2\n"))
        .collect::<String>();
    assert_eq!(interp_body("long_if_chain", steps), format!("{}\n", ifs + 2));
}
