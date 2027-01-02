//! A kept compiler forgets an error once the file that held it is corrected.
//!
//! Each test keeps one compiler across several submissions of a file, as an
//! editor or a REPL would, and asks for `main` after each.

use std::cell::RefCell;
use std::rc::Rc;

use super::code::SourceOwner;
use super::{CodeSubmission, Compiler2, ExecutableNeed, Job, JobRetirement, RootId, RootSubmission, World};
use crate::telemetry::{Capture, ConfiguredTelemetry};

struct Kept {
    compiler: Compiler2<ConfiguredTelemetry>,
    main: RootId,
    diagnostics: Capture,
    heard: usize,
}

impl Kept {
    fn new() -> Self {
        let tel = ConfiguredTelemetry::new();
        let diagnostics = Capture::new();
        diagnostics.install(&tel, &["fz", "diag", "error"]);
        let mut compiler = Compiler2::new(tel);
        let main = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        Self {
            compiler,
            main,
            diagnostics,
            heard: 0,
        }
    }

    fn submit(&mut self, name: &str, text: &str) -> SourceOwner {
        self.compiler.submit_code(CodeSubmission {
            name: Some(name.into()),
            text: text.into(),
        })
    }

    /// What `main` answers now: its value, or every error reported on the way.
    fn ask(&mut self) -> Result<i64, Vec<String>> {
        let answer = self.compiler.run_root_interp(self.main);
        let events = self.diagnostics.events();
        let errors = events[self.heard..]
            .iter()
            .filter_map(|event| event.diagnostic.as_ref())
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();
        self.heard = events.len();
        match answer {
            Ok(value) => {
                assert_eq!(errors, Vec::<String>::new(), "a program that ran reported an error");
                Ok(value)
            }
            Err(failure) => {
                assert_ne!(errors, Vec::<String>::new(), "{failure:?} was reported to nobody");
                Err(errors)
            }
        }
    }
}

/// A file that is refused, and the edit that makes `main` answer 6.
struct Case {
    wrong: &'static str,
    error: &'static str,
    right: &'static str,
}

const CASES: &[Case] = &[
    Case {
        wrong: "def main(), do: nope\n",
        error: "nope",
        right: "def main(), do: 6\n",
    },
    Case {
        wrong: "def main(), do: nope()\n",
        error: "nope/0",
        right: "def main(), do: 6\n",
    },
    Case {
        wrong: "def main(), do: (\n",
        error: "",
        right: "def main(), do: 6\n",
    },
    Case {
        wrong: "@spec main() :: nope\ndef main(), do: 6\n",
        error: "unknown type name `nope`",
        right: "def main(), do: 6\n",
    },
    Case {
        wrong: "@spec main() :: nope\ndef main(), do: 6\n",
        error: "unknown type name `nope`",
        right: "@spec main() :: integer\ndef main(), do: 6\n",
    },
    Case {
        wrong: "@spec f(integer) :: integer\ndef f(x), do: x\ndef main(), do: f(:a)\n",
        error: "f",
        right: "@spec f(integer) :: integer\ndef f(x), do: x\ndef main(), do: f(6)\n",
    },
    Case {
        wrong: "def main(), do: Zed.a()\n",
        error: "module `Zed` is not defined",
        right: "defmodule A do\n  def a(), do: 6\nend\ndef main(), do: A.a()\n",
    },
    Case {
        wrong: "defmodule A do\n  def a(), do: 6\nend\ndef main(), do: A.b()\n",
        error: "b/0",
        right: "defmodule A do\n  def a(), do: 6\nend\ndef main(), do: A.a()\n",
    },
    Case {
        wrong: "defmodule A do\n  def a(), do: 6\nend\ndef main(), do: %A{}\n",
        error: "A",
        right: "defmodule A do\n  def a(), do: 6\nend\ndef main(), do: A.a()\n",
    },
    // The attribute's value is a program of its own, which fails in its turn.
    Case {
        wrong: "defmodule T do\n  @v nope()\n  def v(), do: @v\nend\ndef main(), do: T.v()\n",
        error: "nope/0",
        right: "defmodule T do\n  @v 6\n  def v(), do: @v\nend\ndef main(), do: T.v()\n",
    },
    // The correction takes away what was wrong instead of rewriting it, so
    // nothing reaches the function that failed.
    Case {
        wrong: "def a(), do: nope\ndef main(), do: a()\n",
        error: "nope",
        right: "def main(), do: 6\n",
    },
    Case {
        wrong: "def a(), do: nope\ndef main(), do: a()\n",
        error: "nope",
        right: "def a(), do: nope\ndef main(), do: 6\n",
    },
    Case {
        wrong: "defmodule P do\n  defstruct [:y]\nend\ndef main(), do: %P{x: 6}.y\n",
        error: "x",
        right: "defmodule P do\n  defstruct [:y]\nend\ndef main(), do: %P{y: 6}.y\n",
    },
];

fn assert_recovers(case: &Case, ran_before: bool) {
    let context = format!("ran before: {ran_before}\n{}", case.wrong);
    let mut kept = Kept::new();
    if ran_before {
        kept.submit("one.fz", case.right);
        assert_eq!(kept.ask(), Ok(6), "{context}");
    }
    kept.submit("one.fz", case.wrong);
    let errors = kept.ask().expect_err(&context);
    assert!(
        errors.iter().any(|error| error.contains(case.error)),
        "{context}{errors:?}"
    );
    kept.submit("one.fz", case.right);
    assert_eq!(kept.ask(), Ok(6), "the correction was not taken; {context}");
    assert_eq!(kept.ask(), Ok(6), "{context}");
}

#[test]
fn correcting_the_first_file_a_compiler_saw_makes_it_run() {
    for case in CASES {
        assert_recovers(case, false);
    }
}

#[test]
fn correcting_an_edit_to_a_file_that_ran_makes_it_run_again() {
    for case in CASES {
        assert_recovers(case, true);
    }
}

/// `main` never reaches the type; its file is refused all the same.
#[test]
fn a_bad_type_nothing_reaches_is_refused_until_it_is_corrected() {
    let text = |ty: &str| format!("defmodule T do\n  @type t :: {ty}\nend\ndef main(), do: 6\n");
    let mut kept = Kept::new();
    kept.submit("one.fz", "def main(), do: 6\n");
    assert_eq!(kept.ask(), Ok(6));
    kept.submit("one.fz", &text("nope"));
    assert_eq!(kept.ask(), Err(vec!["unknown type name `nope`".to_string()]));
    kept.submit("one.fz", &text("integer"));
    assert_eq!(kept.ask(), Ok(6));
}

/// A file without the program's entry is an error only while no text has ever
/// defined one: submitting a file adds to what is defined.
#[test]
fn adding_the_missing_entry_makes_it_run() {
    let mut kept = Kept::new();
    kept.submit("one.fz", "def other(), do: 6\n");
    let missing = kept.ask();
    assert!(missing.is_err());
    assert_eq!(kept.ask(), missing);
    kept.submit("one.fz", "def main(), do: 6\n");
    assert_eq!(kept.ask(), Ok(6));
}

/// An error is forgotten because its text changed, never because it was
/// already reported.
#[test]
fn asking_again_without_a_correction_reports_the_same_error() {
    for case in CASES {
        let mut kept = Kept::new();
        kept.submit("one.fz", case.wrong);
        let first = kept.ask();
        assert!(first.is_err(), "{}", case.wrong);
        assert_eq!(kept.ask(), first, "{}", case.wrong);
        assert_eq!(kept.ask(), first, "{}", case.wrong);
    }
}

/// A file is corrected by submitting that file again. Submitting another one
/// leaves the error standing.
#[test]
fn a_broken_file_is_refused_until_that_file_is_corrected() {
    let mut kept = Kept::new();
    kept.submit("main.fz", "def main(), do: 6\n");
    assert_eq!(kept.ask(), Ok(6));
    kept.submit("other.fz", "def broken(\n");
    let refused = kept.ask();
    assert!(refused.is_err());
    kept.submit("main.fz", "def main(), do: 7\n");
    assert_eq!(kept.ask(), refused);
    kept.submit("other.fz", "def mended(), do: 1\n");
    assert_eq!(kept.ask(), Ok(7));
}

/// A body nothing calls is never lowered, whichever edit broke or mended it.
#[test]
fn an_error_in_a_function_nothing_calls_stops_no_program() {
    let mut kept = Kept::new();
    for helper in ["5", "nope", "5"] {
        kept.submit("one.fz", &format!("def a(), do: {helper}\ndef main(), do: 6\n"));
        assert_eq!(kept.ask(), Ok(6), "a() is {helper}");
    }
}

/// A text replaced before it was ever scoped has nothing to say: its jobs
/// retire and name why.
#[test]
fn a_replaced_text_retires_its_jobs() {
    let mut kept = Kept::new();
    let retired = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&retired);
    kept.compiler.telemetry().attach_raw_event2::<World, JobRetirement, _>(
        &["fz", "compiler2", "job", "retired"],
        move |_, _, _, _, retirement| {
            if let Job::IndexCode(owner) = retirement.job {
                observed.borrow_mut().push((owner, retirement.ground.name()));
            }
        },
    );
    let replaced = kept.submit("one.fz", "def main(), do: (\n");
    kept.submit("one.fz", "def main(), do: 6\n");
    assert_eq!(kept.ask(), Ok(6));
    assert_eq!(*retired.borrow(), [(replaced, "replaced_source")]);
}

/// A file is an addition to what is defined, so leaving a module out of its
/// next text does not take the module away.
#[test]
fn a_module_the_next_text_leaves_out_stays_defined() {
    let mut kept = Kept::new();
    kept.submit(
        "one.fz",
        "defmodule A do\n  def a(), do: 6\nend\ndef main(), do: A.a()\n",
    );
    assert_eq!(kept.ask(), Ok(6));
    kept.submit("one.fz", "def main(), do: A.a() + 1\n");
    assert_eq!(kept.ask(), Ok(7));
}
