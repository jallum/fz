//! Code that depends on the processor lives in the two `target` trees and
//! nowhere else: `runtime/src/target` for the term-word layout and the
//! hand-written assembly, `src/compiler2/target` for the code generator's
//! sequences and ABI answers. Nothing outside them asks which processor it
//! runs on, and no step turns a term word into an address except through the
//! one door for it.

use std::fs;
use std::path::{Path, PathBuf};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// The two trees the processor questions live in.
const TARGET_TREES: [&str; 2] = ["runtime/src/target", "src/compiler2/target"];

/// What may not be written outside the target trees: the processor named by a
/// `cfg`, a match on a `target_lexicon::Architecture`, the layout enum the
/// target interface replaced.
const ARCH_QUESTIONS: [&str; 3] = ["target_arch", "Architecture::", "TaggedRefArch"];

/// Test files that check per-architecture machine code or assembly, and so
/// name the architecture they check.
const ARCH_SPECIFIC_TESTS: [&str; 3] = [
    // Fills every register the aarch64 or x86-64 entry saves and reads each back.
    "runtime/src/cold_entry_test.rs",
    // Pins the instructions of a 16-byte head copy per architecture.
    "src/compiler2/native_codegen/closure_head_test.rs",
    // Pins aarch64 field-read instructions.
    "src/compiler2/native_codegen/struct_field_test.rs",
];

/// The calls that read a mask off a term word's layout.
const MASK_READS: [&str; 3] = [".address_mask()", ".payload_mask()", ".raw_address("];

/// A mask read that is itself a door: the layout's own methods, the one
/// function that turns a runtime word into an address, the code generator's
/// two helpers that read a ref word's address and payload, and the constants
/// derived from the layout once.
const MASK_DOORS: [(&str, &str); 9] = [
    ("runtime/src/any_value.rs", "(word & self.address_mask) as usize"),
    ("runtime/src/any_value.rs", "self.address_mask | self.literal_bit()"),
    (
        "runtime/src/any_value.rs",
        "| ((address as u64) & self.payload_mask()),",
    ),
    ("runtime/src/any_value.rs", "self.raw_address(value.word)"),
    (
        "runtime/src/any_value.rs",
        "AnyValueRefPacking::current().raw_address(bits) as *mut u8",
    ),
    (
        "runtime/src/any_value.rs",
        "const LIST_LINK_ADDR_MASK: u64 = AnyValueRefPacking::current().address_mask();",
    ),
    (
        "runtime/src/heap/destination.rs",
        "const ADDRESS_MASK: u64 = AnyValueRefPacking::current().address_mask();",
    ),
    (
        "src/compiler2/native_codegen/clif.rs",
        ".band_imm_u(ref_word, AnyValueRefPacking::current().address_mask() as i64)",
    ),
    (
        "src/compiler2/native_codegen/clif.rs",
        ".band_imm_u(ref_word, AnyValueRefPacking::current().payload_mask() as i64)",
    ),
];

/// Mask reads that go around the doors. Step 2 routes these through one
/// door; the list only shrinks, and an entry that no longer matches a line
/// fails the test so it cannot outlive its fix.
// step 2 routes these through one door
const MASK_BYPASSES_TO_RETIRE: [(&str, &str); 7] = [
    (
        "src/compiler2/native_codegen/prim.rs",
        ".band_imm_u(dest, AnyValueRefPacking::current().address_mask() as i64);",
    ),
    (
        "src/compiler2/native_codegen/list_cell.rs",
        ".band_imm_u(link, AnyValueRefPacking::current().address_mask() as i64)",
    ),
    (
        "runtime/src/heap/deep_copy.rs",
        "let addr = (word & PACKING.address_mask()) as *mut u8;",
    ),
    (
        "runtime/src/heap/gc/forward.rs",
        "let addr = packing.raw_address(word) as *mut u8;",
    ),
    (
        "runtime/src/heap/gc/forward.rs",
        "(word & !AnyValueRefPacking::current().address_mask()) | copy as u64",
    ),
    (
        "runtime/src/any_value.rs",
        "tag if tag.is_heap() => self.word & AnyValueRefPacking::current().payload_mask(),",
    ),
    (
        "runtime/src/any_value.rs",
        "let addr = (bits & AnyValueRefPacking::current().payload_mask()) as *mut u8;",
    ),
];

struct Line {
    file: String,
    number: usize,
    text: String,
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("read a source directory") {
        let path = entry.expect("a directory entry").path();
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            out.push(path);
        }
    }
}

/// Every line of the compiler's and the runtime's sources outside the target
/// trees.
fn lines_outside_the_target_trees() -> Vec<Line> {
    let mut files = Vec::new();
    for tree in ["src", "runtime/src"] {
        rust_files(&Path::new(ROOT).join(tree), &mut files);
    }
    files.sort();
    let mut lines = Vec::new();
    for path in files {
        let file = path
            .strip_prefix(ROOT)
            .expect("under the root")
            .to_string_lossy()
            .into_owned();
        if TARGET_TREES.iter().any(|tree| file.starts_with(tree)) {
            continue;
        }
        let text = fs::read_to_string(&path).expect("read a source file");
        lines.extend(text.lines().enumerate().map(|(index, text)| Line {
            file: file.clone(),
            number: index + 1,
            text: text.trim().to_owned(),
        }));
    }
    lines
}

fn is_test_file(file: &str) -> bool {
    file.ends_with("_test.rs")
}

fn report(hits: &[String]) -> String {
    hits.join("\n")
}

#[test]
fn only_the_target_trees_ask_which_processor_this_is() {
    let hits: Vec<String> = lines_outside_the_target_trees()
        .iter()
        .filter(|line| !ARCH_SPECIFIC_TESTS.contains(&line.file.as_str()))
        .filter(|line| ARCH_QUESTIONS.iter().any(|question| line.text.contains(question)))
        .map(|line| format!("{}:{}: {}", line.file, line.number, line.text))
        .collect();
    assert!(
        hits.is_empty(),
        "these ask which processor this is; move the question behind the target interface:\n{}",
        report(&hits)
    );
}

fn is_listed(list: &[(&str, &str)], line: &Line) -> bool {
    list.iter()
        .any(|(file, text)| *file == line.file && line.text.contains(text))
}

#[test]
fn no_step_reads_a_term_words_address_except_through_a_door() {
    let hits: Vec<String> = lines_outside_the_target_trees()
        .iter()
        .filter(|line| !is_test_file(&line.file))
        .filter(|line| MASK_READS.iter().any(|read| line.text.contains(read)))
        .filter(|line| !is_listed(&MASK_DOORS, line) && !is_listed(&MASK_BYPASSES_TO_RETIRE, line))
        .map(|line| format!("{}:{}: {}", line.file, line.number, line.text))
        .collect();
    assert!(
        hits.is_empty(),
        "these read a mask off a term word around the doors:\n{}",
        report(&hits)
    );
}

#[test]
fn every_listed_bypass_still_exists() {
    let lines = lines_outside_the_target_trees();
    let gone: Vec<String> = MASK_BYPASSES_TO_RETIRE
        .iter()
        .chain(MASK_DOORS.iter())
        .filter(|(file, text)| !lines.iter().any(|line| line.file == *file && line.text.contains(text)))
        .map(|(file, text)| format!("{file}: {text}"))
        .collect();
    assert!(
        gone.is_empty(),
        "a listed line is gone; remove its entry:\n{}",
        report(&gone)
    );
}
