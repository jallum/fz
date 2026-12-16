//! fz-afu.2: jobs start only when their inputs exist.
//!
//! `def main(), do: 1` names 13 job kinds over 2 subjects -- `main/0` and the
//! nested `def/1` macro root it needs compiled first -- 26 subjects in all.
//! Before this fix, `demand_producer_if_needed`'s never-run branch enqueued a
//! job the moment anything demanded its output, regardless of whether the
//! job's own inputs existed yet; the job then discovered its missing input as
//! an early-return wait, one rung per run, and ran again once the fact
//! landed. That produced 44 starts: 26 subjects plus 18 repeats, every one of
//! them a run that concluded with nothing but a blocked fact.
//!
//! A job now declares its gates -- the facts it cannot conclude without,
//! computed from its subject and the facts already present -- and the
//! scheduler checks them before ever starting a never-run job DEMANDED
//! through `World::demand_fact_producer`. A job whose gate is missing is not
//! started; the missing gate's producer is demanded instead. That drops the
//! 44 to 28: every repeat this way saves is a job that would only have
//! discovered its own gate.
//!
//! `World::submit_root` takes the same gated start as every other job: it no
//! longer enqueues `SeedRoot` directly. It demands `RootEntry` through
//! `World::demand_fact_producer`, the same call every gate redirect uses, and
//! `drive::demand_root_frontier_seeds` -- a standing demand shaped exactly
//! like `demand_activation_frontier_analyses` -- keeps re-demanding a
//! submitted root's seed across later drains until `SeedRoot` has actually
//! run. `SeedRoot(main)` and `SeedRoot(def/1)` each run exactly once.
//!
//! One repeat survives: `ScopeCode(user code)` discovers the `def/1` macro
//! root it needs compiled while reading the source -- a wait the job's own
//! walk finds mid-run, never nameable from the subject alone, so it is not a
//! gate. `ScopeCode` runs 3 times for that one subject.
//!
//! `main/0` and the `def/1` macro root both take ground arguments, so both
//! activations are self-keyed: nothing ever asks for `DeriveStaticCallees`,
//! `DeriveRecursive`, or `DeriveInputDemand` on either subject, since keying
//! an activation with no type variables asks no fact at all. That drops 28
//! to 22, and the 26 (kind, subject) pairs to 20.
//!
//! The submission's `CheckDeclarations` asks for its declarations to be
//! checked whether or not anything reaches them. `def main(), do: 1`
//! declares nothing, so the check gates on the source's scope and concludes
//! in its one run: 23 starts over 21 pairs.
//!
//! `main/0` and the `def/1` macro root each own a `TransportReturn` and a
//! `TransportBody` fact, one job each. The macro root takes an input and owns
//! a `TransportInputs` fact too; `main/0` takes none, so nothing asks for its
//! inputs and no job derives them. Five more starts over five more pairs: 28
//! starts over 26 pairs.
//!
//! Every other kind, and every other subject of a gated kind -- including
//! every `SeedRoot` -- runs exactly once.

use crate::fast_hash::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

use super::drive::DependencyKey;
use super::world::{JobCompletion, World};
use super::{CodeSubmission, ExecutableNeed, FactKey, Job, RootSubmission};
use crate::telemetry::ConfiguredTelemetry;

fn job_kind(job: &Job) -> &'static str {
    match job {
        Job::IndexCode(_) => "IndexCode",
        Job::ScopeCode(_) => "ScopeCode",
        Job::CheckDeclarations(_) => "CheckDeclarations",
        Job::DefineModule(_) => "DefineModule",
        Job::DefineModuleInterface(_) => "DefineModuleInterface",
        Job::ExpandFunctionSource(_) => "ExpandFunctionSource",
        Job::DefineFunction(_) => "DefineFunction",
        Job::DeriveTypeDef(_) => "DeriveTypeDef",
        Job::DeriveFunctionContract(_) => "DeriveFunctionContract",
        Job::LowerFunction(_) => "LowerFunction",
        Job::ReifyGuardDispatch(_) => "ReifyGuardDispatch",
        Job::PlanEntryDispatch(_) => "PlanEntryDispatch",
        Job::DeriveStaticCallees(_) => "DeriveStaticCallees",
        Job::DeriveRecursive(_) => "DeriveRecursive",
        Job::DeriveStaticReach(_) => "DeriveStaticReach",
        Job::DeriveExecutableReach(..) => "DeriveExecutableReach",
        Job::DeriveInputDemand(_) => "DeriveInputDemand",
        Job::SeedRoot(_) => "SeedRoot",
        Job::SeedActivation(_) => "SeedActivation",
        Job::AnalyzeActivation(_) => "AnalyzeActivation",
        Job::DeriveExecutableFacts(_) => "DeriveExecutableFacts",
        Job::DeriveCallableConstructionTarget(_) => "DeriveCallableConstructionTarget",
        Job::DeriveRuntimeDemand(_) => "DeriveRuntimeDemand",
        Job::DeriveTransportInputs(_) => "DeriveTransportInputs",
        Job::DeriveTransportReturn(_) => "DeriveTransportReturn",
        Job::DeriveTransportBody(_) => "DeriveTransportBody",
    }
}

/// The 13 job kinds given a static gate (`.agents/docs/fact-engine.md`,
/// "A job's gates"). A blocked-only run of any other kind means a job started
/// before its declared inputs existed.
const GATED_KINDS: &[&str] = &[
    "SeedRoot",
    "DefineFunction",
    "ExpandFunctionSource",
    "ScopeCode",
    "CheckDeclarations",
    "DeriveInputDemand",
    "DeriveRecursive",
    "DeriveRuntimeDemand",
    "LowerFunction",
    "DeriveStaticCallees",
    "DeriveTransportInputs",
    "DeriveTransportReturn",
    "DeriveTransportBody",
];

struct RunRecord {
    subject: String,
    /// This run's conclusion published nothing and left standing waits: the
    /// same shape as a job that started, found an input missing, and
    /// stopped.
    blocked_only: bool,
    blocked: Vec<DependencyKey>,
}

#[test]
fn def_main_do_1_starts_each_job_once_per_subject() {
    let tel = ConfiguredTelemetry::new();
    let runs: Rc<RefCell<Vec<(&'static str, RunRecord)>>> = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&runs);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _world, completion| {
            let blocked_only = completion.step.changed.is_empty() && !completion.step.blocked.is_empty();
            let blocked = completion.step.blocked.iter().map(|use_| use_.fact().clone()).collect();
            observed.borrow_mut().push((
                job_kind(&completion.job),
                RunRecord {
                    subject: format!("{:?}", completion.job),
                    blocked_only,
                    blocked,
                },
            ));
        },
    );

    let mut compiler = super::Compiler2::new(tel);
    let user_source = compiler.submit_code(CodeSubmission {
        name: Some("gated_job_starts.fz".to_string()),
        text: "def main(), do: 1\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let result = compiler
        .run_root_interp(root)
        .expect("def main(), do: 1 should compile and run");
    assert_eq!(result, 1);

    let runs = runs.borrow();
    let subjects_and_kinds = || {
        runs.iter()
            .map(|(kind, record)| format!("{kind} {}", record.subject))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        runs.len(),
        28,
        "expected 28 job starts, saw {}:\n{:#?}",
        runs.len(),
        subjects_and_kinds(),
    );

    let mut per_subject: HashMap<(&'static str, &str), usize> = HashMap::default();
    for (kind, record) in runs.iter() {
        *per_subject.entry((*kind, record.subject.as_str())).or_default() += 1;
    }
    assert_eq!(
        per_subject.len(),
        26,
        "expected 26 distinct (kind, subject) pairs, saw {}",
        per_subject.len(),
    );

    let user_scope_code = format!("{:?}", Job::ScopeCode(user_source));
    for (&(kind, subject), &count) in &per_subject {
        let expected = if kind == "ScopeCode" && subject == user_scope_code {
            3
        } else {
            1
        };
        assert_eq!(
            count, expected,
            "{kind} {subject} ran {count} time(s), expected {expected}"
        );
    }

    // No gated kind may conclude a blocked-only run outside the one
    // explained exception: `ScopeCode(user code)`'s discovered macro waits
    // (see the module doc comment for why that one survives).
    for (kind, record) in runs.iter() {
        if !record.blocked_only {
            continue;
        }
        assert!(
            GATED_KINDS.contains(kind),
            "{kind} {} blocked with nothing produced, but {kind} declares no gate -- this run has no explanation",
            record.subject,
        );
        let is_scope_code_discovery = *kind == "ScopeCode" && record.subject == user_scope_code;
        assert!(
            is_scope_code_discovery,
            "{kind} {} concluded with only a blocked gate fact: {:?} -- its gate should have kept it from \
             starting until that fact existed",
            record.subject, record.blocked,
        );
        for fact in &record.blocked {
            assert!(
                !matches!(
                    fact,
                    DependencyKey::Fact(FactKey::CodeIndexed(_)) | DependencyKey::Fact(FactKey::CodeScoped(_))
                ),
                "ScopeCode(user code) blocked on its own gate fact {fact:?} -- the gate should have kept it \
                 from starting at all",
            );
        }
    }
}

/// The gates a layout job declares name every foreign fact its walk needs: a
/// transport job that starts concludes something rather than discovering a
/// missing input and stopping. Recursion, closure calls and captured callables
/// are the shapes whose reads cross executables.
#[test]
fn a_transport_job_is_never_started_before_the_facts_it_reads_exist() {
    const SOURCE: &str = "\
def swap(0, a, _b), do: a
def swap(n, a, b), do: swap(n - 1, fn x -> b.(x) end, fn y -> a.(y) end)
def thread(0, prev), do: prev
def thread(n, prev), do: thread(n - 1, fn x -> prev.(x) end)
def even(0), do: true
def even(n), do: odd(n - 1)
def odd(0), do: false
def odd(n), do: even(n - 1)
def main() do
  {swap(3, fn x -> x end, fn y -> y + 1 end).(1), thread(3, fn x -> x end).(2), even(4)}
end
";
    let tel = ConfiguredTelemetry::new();
    let early: Rc<RefCell<Vec<String>>> = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&early);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _world, completion| {
            let transport = matches!(
                completion.job,
                Job::DeriveTransportInputs(_) | Job::DeriveTransportReturn(_) | Job::DeriveTransportBody(_)
            );
            if transport && completion.step.changed.is_empty() && !completion.step.blocked.is_empty() {
                observed.borrow_mut().push(format!("{:?}", completion.job));
            }
        },
    );
    let mut compiler = super::Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("transport_gates.fz".to_string()),
        text: SOURCE.to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect("the program compiles and runs");
    assert!(
        early.borrow().is_empty(),
        "transport jobs that started and only blocked: {:#?}",
        early.borrow()
    );
}
