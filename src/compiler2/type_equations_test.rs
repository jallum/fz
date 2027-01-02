//! The type equations a small program states, solved by hand, against the
//! types its analysis builds for them.
//!
//! Each program here is small enough to solve on paper. A function's
//! parameters and its return are the unknowns. Every call says the callee's
//! parameters hold at least what the caller's argument terms hold, and every
//! returning tail says the return holds at least what that tail hands back.
//! The expected types are the least types that satisfy all of them, with one
//! unknown per parameter and one per return. They are written down before the
//! compiler is asked, and they are never edited to match what it builds.
//!
//! A test compiles its program through the path every door takes and judges
//! the type each analysis builds for a term against the expected one, twice:
//!
//! - Settled: what every activation stands on when the compile ends. The
//!   `DEPARTURES` table beside a program names each term whose settled type is
//!   not the expected one.
//! - First: the earliest analysis, in the order they were defined, that built
//!   a term as something the expected type does not hold. On the way to a
//!   fixpoint a type may be smaller than its solution; it may never be
//!   outside it. The `FIRST_DEPARTURE` beside a program names that analysis.
//!
//! Both are work lists. A row leaves when the type is built right, and a row
//! that appears is a regression.
//!
//! The hand solution also says how much asking it takes, and a test holds the
//! compile to that as well:
//!
//! - Rows: with one unknown per parameter, a function stands on one input
//!   row.
//! - Analyses, counted by stages. Stage 0 analyses `main/0`. A call found in
//!   one stage gives the callee its row in the next, and a return found in
//!   one stage reaches its readers in the next. A recursive unknown is folded
//!   the first time its growth wraps its previous value, and the folded value
//!   is final. A function is analysed in each stage in which something it
//!   reads is new: its row, or a return it waits on.
//!
//! The `ASKED` table beside a program states both for each function, and the
//! `EXCESS` table names each function the compile spent more on, with what it
//! spent. A function with more rows than one is either telling apart inputs
//! its clauses answer differently, which the hand solution with one unknown
//! per parameter does not, or carrying rows it could have joined. The table
//! pins the count either way.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::compiler2::types::{Ty, Types};
use crate::compiler2::{
    ActivationEquations, ActivationKey, CodeSubmission, Compiler2, DependencyKey, ExecutableNeed, FactKey, Job,
    JobCompletion, PathResult, RootSubmission, World,
};
use crate::telemetry::ConfiguredTelemetry;

/// How a built type stands to the one the source states.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Built {
    /// The same values.
    Exact,
    /// Every stated value and more: something the source says was forgotten.
    Wider,
    /// Fewer values: the analysis told apart what one unknown per parameter
    /// cannot.
    Narrower,
    /// Each holds a value the other lacks.
    Apart,
    /// The analysis reached no such term.
    Missing,
}

/// One term of one function, with the type the source states for it.
type Stated = (&'static str, &'static str, Ty);

/// One function, with the input rows the hand solution gives it and the
/// analyses its staged ascent takes. `None` where the hand solution does not
/// fix the number of analyses.
type Asked = (&'static str, usize, Option<usize>);

/// One function the compile spent more on than asked: its settled input rows
/// over all its activations, and its analyses.
type Spent = (String, usize, usize);

/// A program compiled to its backend program, with the equations each
/// analysis stood on at the moment it was defined.
struct Compiled {
    compiler: Compiler2<ConfiguredTelemetry>,
    analysed: Vec<ActivationKey>,
    history: Vec<(ActivationKey, ActivationEquations)>,
}

impl Compiled {
    fn of(name: &str, text: &str) -> Self {
        Self::with_telemetry(name, text, ConfiguredTelemetry::new())
    }

    fn with_telemetry(name: &str, text: &str, telemetry: ConfiguredTelemetry) -> Self {
        let analysed: Rc<RefCell<Vec<ActivationKey>>> = Rc::new(RefCell::new(Vec::new()));
        let history: Rc<RefCell<Vec<(ActivationKey, ActivationEquations)>>> = Rc::new(RefCell::new(Vec::new()));
        let (keys, rounds) = (Rc::clone(&analysed), Rc::clone(&history));
        telemetry.attach_raw_event2::<World, ActivationKey, _>(
            &["fz", "compiler2", "activation_analysis", "defined"],
            move |_, _, _, world, activation| {
                keys.borrow_mut().push(activation.clone());
                rounds.borrow_mut().extend(
                    ActivationEquations::of(world, activation).map(|equations| (activation.clone(), equations)),
                );
            },
        );
        let mut compiler = Compiler2::new(telemetry);
        compiler.submit_code(CodeSubmission {
            name: Some(name.to_string()),
            text: text.to_string(),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        compiler
            .drive_root_to_dump_stage(root, super::dump::DumpStage::Backend)
            .unwrap_or_else(|error| panic!("{name} should reach a backend program: {error}"));
        let analysed = analysed.take().into_iter().collect::<BTreeSet<_>>();
        Self {
            compiler,
            analysed: analysed.into_iter().collect(),
            history: history.take(),
        }
    }

    /// The equations every activation of `function` stands on.
    fn equations(&self, function: &str) -> Vec<ActivationEquations> {
        let world = self.compiler.world();
        self.analysed
            .iter()
            .filter_map(|activation| ActivationEquations::of(world, activation))
            .filter(|equations| equations.function == function)
            .collect()
    }

    /// The type `function` gives `term`, joined over its activations. The
    /// term `return` is the function's return.
    fn built(&mut self, function: &str, term: &str) -> Option<Ty> {
        let equations = self.equations(function);
        let found: Vec<Ty> = equations
            .iter()
            .flat_map(|equations| built_in(equations, term))
            .collect();
        let types = self.compiler.world_mut().types_mut();
        found.into_iter().reduce(|joined, ty| types.union(joined, ty))
    }

    fn judge(&mut self, function: &str, term: &str, stated: Ty) -> Built {
        let Some(built) = self.built(function, term) else {
            return Built::Missing;
        };
        let types = self.compiler.world().types();
        match (types.is_subtype(&stated, &built), types.is_subtype(&built, &stated)) {
            (true, true) => Built::Exact,
            (true, false) => Built::Wider,
            (false, true) => Built::Narrower,
            (false, false) => Built::Apart,
        }
    }

    /// Every stated term the analysis built as some other type, with what it
    /// built, in the order the terms were stated.
    fn departures(&mut self, stated: &[Stated]) -> Vec<(String, Built)> {
        stated
            .iter()
            .filter_map(|(function, term, ty)| {
                let built = self.judge(function, term, *ty);
                (built != Built::Exact).then(|| (format!("{function} {term}"), built))
            })
            .collect()
    }

    /// The earliest analysis that built a stated term as something the
    /// statement does not hold: its place in the order of analyses, the term,
    /// and the equations that analysis stood on.
    fn first_departure(&self, stated: &[Stated]) -> Option<(usize, String, &ActivationEquations)> {
        let types = self.compiler.world().types();
        self.history.iter().enumerate().find_map(|(index, (_, equations))| {
            stated
                .iter()
                .filter(|(function, _, _)| *function == equations.function)
                .find(|(_, term, stated)| built_in(equations, term).any(|built| !types.is_subtype(&built, stated)))
                .map(|(function, term, _)| (index, format!("{function} {term}"), equations))
        })
    }

    /// The first departure as a failure prints it: the analysis's equations
    /// in full, so the wrong type is read beside the operands it came from.
    fn first_departure_report(&self, stated: &[Stated]) -> String {
        let Some((index, term, equations)) = self.first_departure(stated) else {
            return "no analysis built a stated term outside its statement".to_string();
        };
        let lines = equations.render(self.compiler.world()).join("\n    ");
        format!(
            "analysis {index} of {} first departs at {term}:\n    {lines}",
            self.history.len()
        )
    }

    /// What the analysis built for each stated term, for a failure to print.
    fn report(&mut self, stated: &[Stated]) -> String {
        let mut lines = Vec::new();
        for (function, term, ty) in stated {
            let verdict = self.judge(function, term, *ty);
            let built = self.built(function, term);
            let types = self.compiler.world().types();
            let built = built.map_or("-".to_string(), |built| types.display(&built));
            lines.push(format!(
                "{function} {term}: {verdict:?}\n    stated {}\n    built  {built}",
                types.display(ty)
            ));
        }
        lines.join("\n")
    }

    /// The input rows `function` settled on, over all its activations.
    fn rows(&self, function: &str) -> usize {
        self.equations(function)
            .iter()
            .map(|equations| equations.rows.len())
            .sum()
    }

    fn analyses(&self, function: &str) -> usize {
        self.history
            .iter()
            .filter(|(_, equations)| equations.function == function)
            .count()
    }

    /// Every asked function the compile spent more on than asked, with what
    /// it spent, in the order the functions were asked.
    fn excess(&self, asked: &[Asked]) -> Vec<Spent> {
        asked
            .iter()
            .filter_map(|(function, rows, analyses)| {
                let (spent_rows, spent_analyses) = (self.rows(function), self.analyses(function));
                let over = spent_rows > *rows || analyses.is_some_and(|analyses| spent_analyses > analyses);
                over.then(|| ((*function).to_string(), spent_rows, spent_analyses))
            })
            .collect()
    }

    /// The earliest analysis that left a function standing on more input
    /// rows than asked: its place in the order of analyses, the function,
    /// the rows it then stood on, and the equations of that analysis.
    fn first_excess(&self, asked: &[Asked]) -> Option<(usize, String, usize, &ActivationEquations)> {
        let mut standing: BTreeMap<&str, BTreeMap<&ActivationKey, usize>> = BTreeMap::new();
        self.history
            .iter()
            .enumerate()
            .find_map(|(index, (activation, equations))| {
                let (function, rows, _) = asked.iter().find(|(function, _, _)| *function == equations.function)?;
                let activations = standing.entry(*function).or_default();
                activations.insert(activation, equations.rows.len());
                let stood: usize = activations.values().sum();
                (stood > *rows).then(|| (index, (*function).to_string(), stood, equations))
            })
    }

    /// The first excess as a failure prints it, with that analysis's
    /// equations, so the rows are read beside the calls that handed them over.
    fn first_excess_report(&self, asked: &[Asked]) -> String {
        let Some((index, function, rows, equations)) = self.first_excess(asked) else {
            return "no analysis left a function on more rows than asked".to_string();
        };
        let lines = equations.render(self.compiler.world()).join("\n    ");
        format!(
            "analysis {index} of {} first leaves {function} on {rows} rows:\n    {lines}",
            self.history.len()
        )
    }

    /// What the compile spent on each asked function, for a failure to print.
    fn spent_report(&self, asked: &[Asked]) -> String {
        asked
            .iter()
            .map(|(function, rows, analyses)| {
                let analyses = analyses.map_or("unstated".to_string(), |analyses| analyses.to_string());
                format!(
                    "{function}: rows asked {rows}, spent {}; analyses asked {analyses}, spent {}",
                    self.rows(function),
                    self.analyses(function)
                )
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn types(&mut self) -> &mut Types {
        self.compiler.world_mut().types_mut()
    }
}

/// Every type `equations` gives `term`: one for each place the body reads or
/// builds it. The term `return` is the return.
fn built_in<'a>(equations: &'a ActivationEquations, term: &'a str) -> Box<dyn Iterator<Item = Ty> + 'a> {
    match term {
        "return" => Box::new(equations.return_answer.and_then(PathResult::value_so_far).into_iter()),
        term => Box::new(
            equations
                .reads
                .iter()
                .chain(&equations.built)
                .filter(move |typed| typed.term == term)
                .filter_map(|typed| typed.ty),
        ),
    }
}

fn pinned(rows: &[(&str, Built)]) -> Vec<(String, Built)> {
    rows.iter().map(|(term, built)| ((*term).to_string(), *built)).collect()
}

fn pinned_spent(rows: &[(&str, usize, usize)]) -> Vec<Spent> {
    rows.iter()
        .map(|(function, rows, analyses)| ((*function).to_string(), *rows, *analyses))
        .collect()
}

/// Holds a compile to what its hand solution asks: the functions it spent
/// more on are exactly the pinned ones, and the first analysis to leave a
/// function on more rows than asked is the pinned one.
fn assert_asked(compiled: &Compiled, asked: &[Asked], first_excess: Option<&str>, excess: &[(&str, usize, usize)]) {
    assert_eq!(
        compiled
            .first_excess(asked)
            .map(|(_, function, _, _)| function)
            .as_deref(),
        first_excess,
        "{}",
        compiled.first_excess_report(asked)
    );
    assert_eq!(
        compiled.excess(asked),
        pinned_spent(excess),
        "{}",
        compiled.spent_report(asked)
    );
}

/// A function that wraps its own answer once per call.
const WRAPS: &str = r#"
def build(0), do: :start
def build(n), do: {n, build(n - 1)}

def main() do
  build(3)
end
"#;

/// `build/1` on paper. Its parameter `n` holds `3` and then `n - 1`: an
/// integer. Its return `r` holds `:start`, and `{n, r}`:
///
/// ```text
/// r = :start | {integer, r}
/// ```
fn wraps_stated(types: &mut Types) -> Vec<Stated> {
    let int = types.int();
    let start = types.atom_lit("start");
    let r = types.recursive(1, |types, binders| {
        let wrapped = types.tuple(&[int, binders[0]]);
        vec![types.union(start, wrapped)]
    })[0];
    vec![
        ("build/1", "p0", int),
        ("build/1", "{p0, build/1(Kernel.-/2(p0, 1))}", types.tuple(&[int, r])),
        ("build/1", "return", r),
    ]
}

const WRAPS_DEPARTURES: &[(&str, Built)] = &[];
const WRAPS_FIRST_DEPARTURE: Option<&str> = None;

/// `build/1`'s ascent on paper. Stage 0 analyses `main/0`, which calls
/// `build/1`. Stage 1 analyses `build/1` on its row `(integer)`: `r` is
/// `:start`. Stage 2 hands `:start` to both readers of `r`; `build/1` now
/// answers `:start | {integer, :start}`, which wraps the `r` before it, so `r`
/// is folded. Stage 3 hands the folded `r` to both. Three analyses each.
const WRAPS_ASKED: &[Asked] = &[("main/0", 1, Some(3)), ("build/1", 1, Some(3))];

/// `build/1` is analysed six times where its ascent has three stages.
const WRAPS_EXCESS: &[(&str, usize, usize)] = &[("build/1", 1, 6)];
const WRAPS_FIRST_EXCESS: Option<&str> = None;

#[test]
fn a_function_that_wraps_its_own_answer_is_typed_as_its_equation_states() {
    let mut compiled = Compiled::of("wraps.fz", WRAPS);
    let stated = wraps_stated(compiled.types());
    assert_eq!(
        compiled.first_departure(&stated).map(|(_, term, _)| term).as_deref(),
        WRAPS_FIRST_DEPARTURE,
        "{}",
        compiled.first_departure_report(&stated)
    );
    assert_eq!(
        compiled.departures(&stated),
        pinned(WRAPS_DEPARTURES),
        "{}",
        compiled.report(&stated)
    );
}

#[test]
fn a_function_that_wraps_its_own_answer_is_asked_no_more_than_its_equation_needs() {
    let compiled = Compiled::of("wraps.fz", WRAPS);
    assert_asked(&compiled, WRAPS_ASKED, WRAPS_FIRST_EXCESS, WRAPS_EXCESS);
}

/// A function that rebuilds one list in front of another.
const APPENDS: &str = r#"
def append([], ys), do: ys
def append([x | xs], ys), do: [x | append(xs, ys)]

def main() do
  append([:a, :b, :c], [:d])
end
"#;

/// `append/2` on paper. `main/0` builds two literals, each a list of exactly
/// the cells written. `append/2`'s first parameter holds the first literal and then its
/// own tail, so it is the literal's four suffixes and nothing else. Its second
/// parameter is handed on unchanged. Its return `r` holds the second
/// parameter, and one element in front of `r`:
///
/// ```text
/// p0 = [:a, :b, :c] | [:b, :c] | [:c] | []
/// p1 = [:d]
/// r  = [:d] | [:a | :b | :c | r]
/// ```
fn appends_stated(types: &mut Types) -> Vec<Stated> {
    let (a, b, c, d) = (
        types.atom_lit("a"),
        types.atom_lit("b"),
        types.atom_lit("c"),
        types.atom_lit("d"),
    );
    let empty = types.empty_list();
    let suffix_c = types.cons_cell(c, empty);
    let suffix_b = types.cons_cell(b, suffix_c);
    let literal = types.cons_cell(a, suffix_b);
    let tails = [suffix_b, suffix_c, empty]
        .into_iter()
        .reduce(|joined, suffix| types.union(joined, suffix))
        .expect("three suffixes");
    let suffixes = types.union(literal, tails);
    let element = [a, b, c]
        .into_iter()
        .reduce(|joined, atom| types.union(joined, atom))
        .expect("three elements");
    let rest = types.cons_cell(d, empty);
    let r = types.recursive(1, |types, binders| {
        let longer = types.cons_cell(element, binders[0]);
        vec![types.union(rest, longer)]
    })[0];
    vec![
        ("main/0", "[:a, :b, :c]", literal),
        ("main/0", "[:d]", rest),
        ("append/2", "p0", suffixes),
        ("append/2", "p1", rest),
        ("append/2", "p0.head", element),
        ("append/2", "p0.tail", tails),
        (
            "append/2",
            "[p0.head | append/2(p0.tail, p1)]",
            types.cons_cell(element, r),
        ),
        ("append/2", "return", r),
    ]
}

/// Both literals lose their length where they are built, the first loses its
/// first cell on the way into the call, and the rebuilt list no longer says
/// that `:d` comes last. Only the head the pattern reads is as stated.
const APPENDS_DEPARTURES: &[(&str, Built)] = &[
    ("main/0 [:a, :b, :c]", Built::Wider),
    ("main/0 [:d]", Built::Wider),
    ("append/2 p0", Built::Wider),
    ("append/2 p1", Built::Wider),
    ("append/2 p0.tail", Built::Wider),
    ("append/2 [p0.head | append/2(p0.tail, p1)]", Built::Wider),
    ("append/2 return", Built::Wider),
];

/// The first wrong type is the literal itself: `main/0` builds `[:a, :b, :c]`
/// as a first cell over a list of any length of the three atoms.
const APPENDS_FIRST_DEPARTURE: Option<&str> = Some("main/0 [:a, :b, :c]");

#[test]
fn a_function_that_rebuilds_a_list_is_typed_as_its_equations_state() {
    let mut compiled = Compiled::of("appends.fz", APPENDS);
    let stated = appends_stated(compiled.types());
    assert_eq!(
        compiled.first_departure(&stated).map(|(_, term, _)| term).as_deref(),
        APPENDS_FIRST_DEPARTURE,
        "{}",
        compiled.first_departure_report(&stated)
    );
    assert_eq!(
        compiled.departures(&stated),
        pinned(APPENDS_DEPARTURES),
        "{}",
        compiled.report(&stated)
    );
}

/// `append/2`'s ascent on paper. Stage 0 analyses `main/0`. Stage 1 analyses
/// `append/2` on the literal, and stages 2, 3 and 4 as its first parameter
/// gains `[:b, :c]`, `[:c]` and `[]`. At stage 4 the first clause is reached
/// and `r` is `[:d]`. Stage 5 hands `[:d]` to both readers of `r`; `append/2`
/// now answers `[:d] | [element, :d]`, which wraps the `r` before it, so `r`
/// is folded. Stage 6 hands the folded `r` to both. Six analyses of
/// `append/2` and three of `main/0`.
const APPENDS_ASKED: &[Asked] = &[("main/0", 1, Some(3)), ("append/2", 1, Some(6))];
const APPENDS_EXCESS: &[(&str, usize, usize)] = &[];
const APPENDS_FIRST_EXCESS: Option<&str> = None;

#[test]
fn a_function_that_rebuilds_a_list_is_asked_no_more_than_its_equations_need() {
    let compiled = Compiled::of("appends.fz", APPENDS);
    assert_asked(&compiled, APPENDS_ASKED, APPENDS_FIRST_EXCESS, APPENDS_EXCESS);
}

/// A decoder cut down to its frame stack: an object pushes a tag and the
/// accumulator it interrupts, each key is pushed above them, and a finished
/// value pops them again.
const FRAMES: &str = r#"
defmodule J do
  def value(<<?1, rest::bits>>, acc, stack), do: continue(rest, acc, stack, 1)
  def value(<<?{, rest::bits>>, acc, stack), do: object_start(rest, acc, stack)
  def object_start(<<?", rest::bits>>, old_acc, stack0), do: key(rest, [], [:object, old_acc | stack0])
  def key(<<?", rest::bits>>, acc, stack), do: object_value(rest, acc, stack, "k")
  def object_value(<<?:, rest::bits>>, acc, stack, key), do: value(rest, acc, [key | stack])
  def object_push(<<?}, rest::bits>>, acc0, stack0, value, key) do
    acc = [{key, value} | acc0]
    [_, old_acc | stack] = stack0
    continue(rest, old_acc, stack, acc)
  end
  def object_push(<<?,, rest::bits>>, acc0, stack, value, key), do: key(rest, [{key, value} | acc0], stack)
  def continue(rest, acc, stack0, value) do
    case stack0 do
      [] -> {value, acc, rest}
      [key | stack] -> object_push(rest, acc, stack, value, key)
    end
  end
end

def main() do
  J.value("{\"\":{\"\":1}}", [], [])
end
"#;

/// The frame-stack decoder on paper.
///
/// Three unknowns carry the whole program: `v`, a decoded value; `a`, an
/// accumulator of an object's pairs; and `s`, the stack at `value/3`.
///
/// - `value/3` is entered with `acc = []` and `stack = []` from `main/0`, and
///   with `acc` and `[key | stack]` from `object_value/4`.
/// - `object_start/3` hands `key/3` the stack `[:object, old_acc | stack0]`
///   and the accumulator `[]`; `object_push/5`'s second clause hands it the
///   stack it was given and `[{key, value} | acc0]`.
/// - `continue/4` pops the key and hands the rest to `object_push/5`, whose
///   first clause pops the tag and the saved accumulator and hands
///   `continue/4` the stack below them and the value `[{key, value} | acc0]`.
///
/// So the stack `value/3` and `continue/4` see is empty or one whole frame
/// above itself, the stack `key/3`, `object_value/4` and `object_push/5` see
/// is that frame without its key, and the accumulator and the value are the
/// pairs:
///
/// ```text
/// s = [] | [binary, :object, a | s]
/// k = [:object, a | s]
/// a = [] | [{binary, v} | a]
/// v = integer | [{binary, v} | a]
/// ```
///
/// Every function ends in a call into the same cycle, so each returns what
/// `continue/4`'s first clause builds: `{v, a, bitstring}`.
fn frames_stated(types: &mut Types) -> Vec<Stated> {
    let int = types.int();
    let binary = types.str_t();
    let bitstring = types.bitstring();
    let empty = types.empty_list();
    let object = types.atom_lit("object");
    let solved = types.recursive(3, |types, binders| {
        let (v, a, s) = (binders[0], binders[1], binders[2]);
        let pair = types.tuple(&[binary, v]);
        let pairs = types.cons_cell(pair, a);
        let below_tag = types.cons_cell(a, s);
        let below_key = types.cons_cell(object, below_tag);
        let frame = types.cons_cell(binary, below_key);
        vec![
            types.union(int, pairs),
            types.union(empty, pairs),
            types.union(empty, frame),
        ]
    });
    let (v, a, s) = (solved[0], solved[1], solved[2]);
    let pair = types.tuple(&[binary, v]);
    let pairs = types.cons_cell(pair, a);
    let below_tag = types.cons_cell(a, s);
    let k = types.cons_cell(object, below_tag);
    let frame = types.cons_cell(binary, k);
    let answer = types.tuple(&[v, a, bitstring]);
    vec![
        ("J.value/3", "p1", a),
        ("J.value/3", "p2", s),
        ("J.value/3", "return", answer),
        ("J.object_start/3", "p1", a),
        ("J.object_start/3", "p2", s),
        ("J.object_start/3", "[:object, p1 | p2]", k),
        ("J.key/3", "p1", a),
        ("J.key/3", "p2", k),
        ("J.object_value/4", "p1", a),
        ("J.object_value/4", "p2", k),
        ("J.object_value/4", "p3", binary),
        ("J.object_value/4", "[p3 | p2]", frame),
        ("J.continue/4", "p1", a),
        ("J.continue/4", "p2", s),
        ("J.continue/4", "p3", v),
        ("J.continue/4", "p2.head", binary),
        ("J.continue/4", "p2.tail", k),
        ("J.continue/4", "{p3, p1, p0}", answer),
        ("J.continue/4", "return", answer),
        ("J.object_push/5", "p1", a),
        ("J.object_push/5", "p2", k),
        ("J.object_push/5", "p3", v),
        ("J.object_push/5", "p4", binary),
        ("J.object_push/5", "{p4, p3}", pair),
        ("J.object_push/5", "[{p4, p3} | p1]", pairs),
        ("J.object_push/5", "p2.tail.head", a),
        ("J.object_push/5", "p2.tail.tail", s),
        ("J.object_push/5", "return", answer),
    ]
}

/// Every settled list in the cycle is wider than stated: the frames, the
/// accumulator and the value are one flat element type, so a key may be a
/// tag, a tag may be an accumulator, and a pair may hold a stack.
const FRAMES_DEPARTURES: &[(&str, Built)] = &[
    ("J.value/3 p1", Built::Wider),
    ("J.value/3 p2", Built::Wider),
    ("J.value/3 return", Built::Wider),
    ("J.object_start/3 p1", Built::Wider),
    ("J.object_start/3 p2", Built::Wider),
    ("J.object_start/3 [:object, p1 | p2]", Built::Wider),
    ("J.key/3 p1", Built::Wider),
    ("J.key/3 p2", Built::Wider),
    ("J.object_value/4 p1", Built::Wider),
    ("J.object_value/4 p2", Built::Wider),
    ("J.object_value/4 [p3 | p2]", Built::Wider),
    ("J.continue/4 p1", Built::Wider),
    ("J.continue/4 p2", Built::Wider),
    ("J.continue/4 p3", Built::Wider),
    ("J.continue/4 p2.head", Built::Wider),
    ("J.continue/4 p2.tail", Built::Wider),
    ("J.continue/4 {p3, p1, p0}", Built::Wider),
    ("J.continue/4 return", Built::Wider),
    ("J.object_push/5 p1", Built::Wider),
    ("J.object_push/5 p2", Built::Wider),
    ("J.object_push/5 p3", Built::Wider),
    ("J.object_push/5 p4", Built::Wider),
    ("J.object_push/5 {p4, p3}", Built::Wider),
    ("J.object_push/5 [{p4, p3} | p1]", Built::Wider),
    ("J.object_push/5 p2.tail.head", Built::Wider),
    ("J.object_push/5 p2.tail.tail", Built::Wider),
    ("J.object_push/5 return", Built::Wider),
];

/// The first wrong type is a construction. `object_start/3` is handed an
/// exact accumulator and an exact stack, two frames deep at most, and builds
/// the stack above them as one head over a union of every cell below it.
const FRAMES_FIRST_DEPARTURE: Option<&str> = Some("J.object_start/3 [:object, p1 | p2]");

#[test]
fn a_frame_stack_is_typed_as_its_equations_state() {
    let mut compiled = Compiled::of("frames.fz", FRAMES);
    let stated = frames_stated(compiled.types());
    assert_eq!(
        compiled.first_departure(&stated).map(|(_, term, _)| term).as_deref(),
        FRAMES_FIRST_DEPARTURE,
        "{}",
        compiled.first_departure_report(&stated)
    );
    assert_eq!(
        compiled.departures(&stated),
        pinned(FRAMES_DEPARTURES),
        "{}",
        compiled.report(&stated)
    );
}

/// The frame stack on paper has one row per function: one unknown per
/// parameter. The hand solution does not fix its number of analyses. Three
/// unknowns (`v`, `a` and `s`) are recursive through one another, and how
/// many stages they take depends on when each is folded, which the solution
/// does not say.
const FRAMES_ASKED: &[Asked] = &[
    ("main/0", 1, None),
    ("J.value/3", 1, None),
    ("J.object_start/3", 1, None),
    ("J.key/3", 1, None),
    ("J.object_value/4", 1, None),
    ("J.continue/4", 1, None),
    ("J.object_push/5", 1, None),
];

/// Every function of the cycle but `object_push/5` settles on two rows, where
/// the stack is told apart as empty or one frame deep: the row that enters the
/// cycle from outside, and the one rung the recursion climbs beside it.
/// `object_push/5` is entered only from inside, so it holds one.
const FRAMES_EXCESS: &[(&str, usize, usize)] = &[
    ("J.value/3", 2, 17),
    ("J.object_start/3", 2, 12),
    ("J.key/3", 2, 18),
    ("J.object_value/4", 2, 11),
    ("J.continue/4", 2, 19),
];

/// The first second row is `value/3`'s: entered from `main/0` with an empty
/// stack, it is entered again from `object_value/4` with a stack one frame
/// deep, and the two stand as separate rows.
const FRAMES_FIRST_EXCESS: Option<&str> = Some("J.value/3");

/// The analyses the frame stack takes, as measured: no hand solution stands
/// behind this number.
const FRAMES_ANALYSES: usize = 105;

#[test]
fn a_frame_stack_is_asked_no_more_than_its_equations_need() {
    let telemetry = ConfiguredTelemetry::new();
    let changes = Rc::new(Cell::new(0));
    let unchanged = Rc::new(Cell::new(0));
    let (changed_wakes, unchanged_wakes) = (Rc::clone(&changes), Rc::clone(&unchanged));
    let previous = RefCell::new(BTreeMap::new());
    telemetry.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, world, completion| {
            let Job::AnalyzeActivation(activation) = &completion.job else {
                return;
            };
            if world.function_ref(activation.function).name() != "continue" {
                return;
            }
            let current = world.activation_return_evidence(activation);
            let prior = previous.borrow_mut().insert(activation.clone(), current).flatten();
            let moved = match (prior, current) {
                (Some(PathResult::Value(prior)), Some(PathResult::Value(current)))
                | (Some(PathResult::ValueSoFar(prior, _)), Some(PathResult::ValueSoFar(current, _))) => {
                    !world.types().is_equivalent(&prior, &current)
                }
                _ => prior != current,
            };
            let fact = DependencyKey::Fact(FactKey::ReturnType(activation.clone()));
            let published = completion
                .changed
                .iter()
                .any(|change| change.key == fact && change.content_changed());
            if !published {
                return;
            }
            for wake in &completion.wakes {
                if wake.cause.fact() == &fact
                    && let Job::AnalyzeActivation(reader) = &wake.job
                    && world.function_ref(reader.function).name() == "object_push"
                {
                    let count = if moved { &changed_wakes } else { &unchanged_wakes };
                    count.set(count.get() + 1);
                }
            }
        },
    );
    let compiled = Compiled::with_telemetry("frames.fz", FRAMES, telemetry);
    assert!(
        changes.get() > 0,
        "object_push/5 must wake when its whole return evidence changes"
    );
    assert_eq!(
        unchanged.get(),
        0,
        "a row update must not wake object_push/5 through unchanged whole return evidence"
    );
    assert_asked(&compiled, FRAMES_ASKED, FRAMES_FIRST_EXCESS, FRAMES_EXCESS);
    assert_eq!(
        compiled.history.len(),
        FRAMES_ANALYSES,
        "{}",
        compiled.spent_report(FRAMES_ASKED)
    );
}
