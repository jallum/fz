use super::*;

#[test]
fn recursive_frame_equations_follow_pushes_through_two_helpers() {
    let guarded = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, []=s), do: push_a(rest,s)
  def scan(<<2, rest::binary>>, [:a, :m | s]), do: scan(rest, s)
  def scan(<<1, rest::binary>>, []=s), do: push_b(rest,s)
  def scan(<<3, rest::binary>>, [:b, :n | s]), do: scan(rest, s)
  def scan(<<>>, [:a,:m,:b,:n|_]), do: :mixed
  def scan(<<>>, _), do: :done
  def push_a(rest,s), do: scan(rest, [:a,:m | s])
  def push_b(rest,s), do: scan(rest, [:b,:n | s])
end
def main(), do: Frames.scan(<<0,1,3>>, [])
"#;
    for (source, expected) in [
        (guarded.to_owned(), ":done"),
        (guarded.replace("[]=s", "s"), ":done | :mixed"),
    ] {
        let (_, answer) = semantic_reachability_for_source("frame_equations.fz", &source, "scan", 2);
        assert_eq!(answer, expected);
    }
}

/// A stack cycle that calls a library function while it pops a frame cannot be
/// solved until that library module's interface is known. The analysis waits
/// for it rather than typing the stack as a plain list in the meantime: a plain
/// list forgets which cells were pushed together, so `[:a, :n | _]` would look
/// reachable, and the rows built on it would stay. No analysis of `scan`, early
/// or late, may see that clause.
#[test]
fn a_stack_cycle_waits_for_the_interface_of_a_library_call_it_makes() {
    let source = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, acc, s), do: push_a(rest, acc, s)
  def scan(<<1, rest::binary>>, acc, s), do: push_b(rest, acc, s)
  def scan(<<2, rest::binary>>, acc, [:a, :m | s]), do: scan(rest, :lists.reverse(acc), s)
  def scan(<<3, rest::binary>>, acc, [:b, :n | s]), do: scan(rest, :lists.reverse(acc), s)
  def scan(<<>>, _, [:a, :n | _]), do: :mixed
  def scan(<<>>, _, _), do: :done
  def push_a(rest, acc, s), do: scan(rest, [1 | acc], [:a, :m | s])
  def push_b(rest, acc, s), do: scan(rest, [2 | acc], [:b, :n | s])
end
def main(), do: Frames.scan(<<0, 1, 3>>, [], [])
"#;
    const MIXED: u32 = 4;
    let (analyses, answer) = semantic_analyses_for_source("library_call_frames.fz", source, "scan", 3);
    for (n, reachable) in analyses.iter().enumerate() {
        assert!(
            !reachable.contains(&MIXED),
            "analysis {n} of scan/3 saw the never-pushed frame [:a, :n] as reachable: {reachable:?}"
        );
    }
    assert_eq!(answer, ":done");
}

/// A stack seeded with a literal list starts from exactly those cells: here one
/// `:top` under every frame. A list type of unknown length would let a pop see
/// `:top` twice, or a frame never pushed, so neither clause may ever look
/// reachable.
#[test]
fn a_stack_cycle_seeded_with_a_literal_list_starts_from_its_cells() {
    let source = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, s), do: push_a(rest, s)
  def scan(<<1, rest::binary>>, s), do: push_b(rest, s)
  def scan(<<2, rest::binary>>, [:a, :m | s]), do: scan(rest, s)
  def scan(<<3, rest::binary>>, [:b, :n | s]), do: scan(rest, s)
  def scan(<<>>, [:a, :n | _]), do: :mixed
  def scan(<<>>, [:top, :top | _]), do: :doubled
  def scan(<<>>, _), do: :done
  def push_a(rest, s), do: scan(rest, [:a, :m | s])
  def push_b(rest, s), do: scan(rest, [:b, :n | s])
end
def main(), do: Frames.scan(<<0, 1, 3>>, [:top])
"#;
    const MIXED: u32 = 4;
    const DOUBLED: u32 = 5;
    let (analyses, answer) = semantic_analyses_for_source("seeded_frames.fz", source, "scan", 2);
    for (n, reachable) in analyses.iter().enumerate() {
        assert!(
            !reachable.contains(&MIXED) && !reachable.contains(&DOUBLED),
            "analysis {n} of scan/2 saw a stack the seed [:top] cannot reach: {reachable:?}"
        );
    }
    assert_eq!(answer, ":done");
}

#[test]
fn source_relation_seed_withdrawal_matches_a_fresh_world_in_both_orders() {
    const FRAMES: &str = r#"defmodule Frames do
  def walk(<<_::1, rest::bits>>, :seed_short, _, stack), do: check(rest, :finish, :short, [:frame, :saved | stack])
  def walk(<<_::1, rest::bits>>, :seed_long, _, stack), do: check(rest, :grow, :long, [:frame, :saved | stack])
  def walk(<<_::1, rest::bits>>, :grow, flag, stack), do: check(rest, :finish, flag, [:frame, :saved | stack])

  def check(_, :finish, flag, [:frame, :saved | _] = stack), do: finish(flag, stack)
  def check(rest, :grow, flag, stack), do: walk(rest, :grow, flag, stack)
  def check(rest, :pop, flag, [:frame, :saved | tail]), do: walk(rest, :grow, flag, tail)

  def finish(:short, [:frame, :saved]), do: :short
  def finish(:short, [:frame, :saved, :frame, :saved | _]), do: :wrong_short
  def finish(:long, [:frame, :saved, :frame, :saved]), do: :long
  def finish(:long, [:frame, :saved]), do: :wrong_long

end
"#;
    const SHARED: &str = r#"
defmodule Publishers do
  def short_seed(), do: Frames.walk(<<0, 0>>, :seed_short, :initial, [])
  def long_seed(), do: Frames.walk(<<128, 0>>, :seed_long, :initial, [])
end
"#;
    let run = |edits: &[&str]| -> Vec<String> {
        let tel = ConfiguredTelemetry::new();
        let functions = FunctionCapture::new();
        functions.install(&tel);
        let returns = ReturnTypeCapture::new();
        returns.install(&tel);
        let mut world = crate::compiler2::World::new();
        world.submit_code(Some("withdrawal_frames.fz".into()), FRAMES.to_owned());
        world.submit_code(Some("withdrawal_publishers.fz".into()), SHARED.to_owned());
        let source_name = || Some("withdrawal_main.fz".to_owned());
        world.submit_code(source_name(), format!("def main(), do: {}\n", edits[0]));
        let root = world.submit_root(None, "main".to_owned(), 0, ExecutableNeed::Value);
        let mut output = Vec::new();
        for (index, expression) in edits.iter().enumerate() {
            if index != 0 {
                world.submit_code(source_name(), format!("def main(), do: {expression}\n"));
            }
            assert_resolved(
                crate::compiler2::drive::ExecutionContext::new(&mut world, &tel).drive(),
                expression,
            );
            let main = function_id(&functions, "main", 0);
            let answer = returns.last_for_function(root, main).return_ty;
            output.push(world.types().display(&answer));
        }
        output
    };
    let forward = [
        "{Publishers.short_seed(), Publishers.long_seed()}",
        "Publishers.short_seed()",
        "{Publishers.long_seed(), Publishers.short_seed()}",
        "Publishers.long_seed()",
        "{Publishers.short_seed(), Publishers.long_seed()}",
    ];
    let reverse = [
        "{Publishers.long_seed(), Publishers.short_seed()}",
        "Publishers.long_seed()",
        "{Publishers.short_seed(), Publishers.long_seed()}",
        "Publishers.short_seed()",
        "{Publishers.long_seed(), Publishers.short_seed()}",
    ];
    for (edits, expected) in [
        (
            &forward,
            [
                "{:short, :long}",
                ":short",
                "{:long, :short}",
                ":long",
                "{:short, :long}",
            ],
        ),
        (
            &reverse,
            [
                "{:long, :short}",
                ":long",
                "{:short, :long}",
                ":short",
                "{:long, :short}",
            ],
        ),
    ] {
        let fresh: Vec<_> = edits.iter().map(|item| run(&[*item]).pop().unwrap()).collect();
        let retained = run(edits);
        assert_eq!(fresh, expected, "fresh compiler answers");
        assert_eq!(
            retained, expected,
            "retained compiler after each seed withdrawal and restoration"
        );
    }
}

#[test]
fn source_equation_preserves_narrow_stack_calls_with_opaque_operands() {
    let source = r#"defmodule CallerFrames do
  def short_flag(), do: :short
  def long_flag(), do: :long

  def walk(<<0::1, rest::bits>>, :start, _, stack), do: check(rest, :finish, short_flag(), [:frame, :saved | stack])
  def walk(<<1::1, rest::bits>>, :start, _, stack), do: check(rest, :grow, long_flag(), [:frame, :saved | stack])
  def walk(<<_::1, rest::bits>>, :grow, flag, stack), do: check(rest, :finish, flag, [:frame, :saved | stack])

  def check(_, :finish, flag, [:frame, :saved | _] = stack), do: finish(flag, stack)
  def check(rest, :grow, flag, stack), do: walk(rest, :grow, flag, stack)
  def check(_, :pop, flag, [:frame, :saved | tail]), do: walk(<<>>, :grow, flag, tail)

  def finish(:short, [:frame, :saved]), do: :short
  def finish(:short, [:frame, :saved, :frame, :saved | _]), do: :wrong_short
  def finish(:long, [:frame, :saved, :frame, :saved]), do: :long
  def finish(:long, [:frame, :saved]), do: :wrong_long

  def observed(bytes), do: walk(bytes, :start, :initial, [])
end
def main(), do: {CallerFrames.observed(<<0, 0>>), CallerFrames.observed(<<128, 0>>)}
"#;
    let (_, answer) = semantic_reachability_for_source("opaque_stack_calls.fz", source, "observed", 1);
    assert_eq!(answer, ":long | :short");
}

#[test]
fn a_common_stack_push_preserves_the_opaque_flags_exact_suffix() {
    let source = r#"defmodule Frames do
  def flag(:short), do: :short
  def flag(:long), do: :long

  def walk(<<0::1, rest::bits>>, :start, _, stack), do: append(rest, flag(:short), stack)
  def walk(<<1::1, rest::bits>>, :start, _, stack), do: append(rest, flag(:long), [:frame, :saved | stack])
  def walk(rest, :restore, flag, stack), do: append(rest, flag, stack)

  def append(rest, flag, stack), do: check(rest, flag, [:frame, :saved | stack])
  def check(<<1::1, rest::bits>>, flag, [:frame, :saved | tail]), do: walk(rest, :restore, flag, tail)
  def check(_, flag, [:frame, :saved | _] = stack), do: finish(flag, stack)

  def finish(:short, [:frame, :saved]), do: :short
  def finish(:short, [:frame, :saved, :frame, :saved | _]), do: :wrong_short
  def finish(:long, [:frame, :saved, :frame, :saved]), do: :long
  def finish(:long, [:frame, :saved]), do: :wrong_long
  def observed(bytes), do: walk(bytes, :start, :initial, [])
end

def main(), do: {Frames.observed(<<64, 0>>), Frames.observed(<<192, 0>>)}
"#;
    let opposite_flags = source
        .replace("flag(:short), do: :short", "flag(:short), do: :long")
        .replace("flag(:long), do: :long", "flag(:long), do: :short");
    for (source, short_flag, long_flag) in [(source, "short", "long"), (&opposite_flags, "long", "short")] {
        let tel = ConfiguredTelemetry::new();
        let functions = FunctionCapture::new();
        functions.install(&tel);
        let offers = Rc::new(RefCell::new(Vec::new()));
        let capture = Rc::clone(&offers);
        tel.attach_raw_event2::<World, crate::compiler2::world::JobCompletion, _>(
            &["fz", "compiler2", "activation_inputs", "defined"],
            move |_, _, _, world, completion| {
                let Job::AnalyzeActivation(publisher) = &completion.job else {
                    return;
                };
                for target in &completion.activation_input_changed {
                    let Some(input) = world
                        .activation_inputs
                        .contribution(world.types(), target, &completion.job)
                    else {
                        continue;
                    };
                    for row in input.rows() {
                        if let [_, flag, stack] = row.columns() {
                            capture
                                .borrow_mut()
                                .push((publisher.function, target.function, *flag, *stack));
                        }
                    }
                }
            },
        );
        let mut world = World::new();
        world.submit_code(Some("common_stack_push.fz".into()), source.to_owned());
        world.submit_root(None, "main".to_owned(), 0, ExecutableNeed::Value);
        assert_resolved(
            crate::compiler2::drive::ExecutionContext::new(&mut world, &tel).drive(),
            "the witnessed push and recursive pop both settle",
        );
        let append = function_id(&functions, "append", 3);
        let check = function_id(&functions, "check", 3);
        let types = world.types_mut();
        let short_flag = types.atom_lit(short_flag);
        let long_flag = types.atom_lit(long_flag);
        let frame = types.atom_lit("frame");
        let saved = types.atom_lit("saved");
        let end = types.empty_list();
        let saved_end = types.cons_cell(saved, end);
        let short = types.cons_cell(frame, saved_end);
        let saved_short = types.cons_cell(saved, short);
        let long = types.cons_cell(frame, saved_short);
        let delivered = offers.borrow();
        let has = |wanted_flag, wanted_stack| {
            delivered.iter().any(|&(from, to, flag, stack)| {
                from == append
                    && to == check
                    && !types.is_disjoint(&flag, &wanted_flag)
                    && !types.is_disjoint(&stack, &wanted_stack)
            })
        };
        assert!(
            has(short_flag, short) && has(long_flag, long),
            "both actual pushes must publish"
        );
        assert!(!has(short_flag, long), "the short caller acquired the long suffix");
        assert!(!has(long_flag, short), "the long caller acquired the empty suffix");
    }
}

// The solver follows a tail call between members of one stack family, so only
// there does an analysis publish the call site's targets as a fact; a call out
// of the family, or from a function with no family, is data alone.
#[test]
fn a_call_sites_targets_are_published_only_where_the_solver_follows_it() {
    const SOURCE: &str = r#"defmodule Frames do
  def scan(<<0, rest::binary>>, s), do: push(rest, s)
  def scan(<<2, rest::binary>>, [:a, :m | s]), do: scan(rest, s)
  def scan(<<9, _::binary>>, _), do: done()
  def scan(<<>>, _), do: :done
  def push(rest, s), do: scan(rest, [:a, :m | s])
  def done(), do: :stopped
end
def main(), do: Frames.scan(<<0, 2>>, [])
"#;
    let telemetry = ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&telemetry);
    let mut compiler = Compiler2::new(telemetry);
    compiler.submit_code(CodeSubmission {
        name: Some("followed_call_sites.fz".into()),
        text: SOURCE.into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect("execute the program");

    let world = compiler.world();
    let family = [function_id(&functions, "scan", 2), function_id(&functions, "push", 2)];
    let program = [family[0], family[1], function_id(&functions, "main", 0)];
    let analyses: Vec<_> = world
        .work_graph
        .facts()
        .keys()
        .filter_map(|key| match key {
            crate::compiler2::drive::DependencyKey::Fact(FactKey::ActivationAnalyzed(activation))
                if program.contains(&activation.function) =>
            {
                Some(activation.clone())
            }
            _ => None,
        })
        .collect();
    let mut followed = 0;
    let mut unfollowed = 0;
    for activation in &analyses {
        let published = world.job_outputs(&Job::AnalyzeActivation(activation.clone()));
        let analysis = world.activation_analysis(activation).expect("a settled analysis");
        for &callsite in &analysis.callsites {
            let site = crate::compiler2::CallSiteKey {
                activation: activation.clone(),
                callsite,
            };
            let summary = world.callsite_summary(&site).expect("a reached call site's summary");
            let calls_family_member = summary.targets.iter().any(
                |target| matches!(target.callee, crate::compiler2::SelectedCallee::Function(f) if family.contains(&f)),
            );
            let expected = calls_family_member && family.contains(&activation.function);
            assert_eq!(
                published.contains(&FactKey::CallSiteTargets(site.clone())),
                expected,
                "targets of {site:?} are a fact exactly when a family member tail-calls a family member",
            );
            assert!(
                world.callsite_targets(&site).is_some() || summary.targets.is_empty(),
                "the targets stay world data for every reached call site"
            );
            if expected {
                followed += 1;
            } else {
                unfollowed += 1;
            }
        }
    }
    assert!(followed >= 2, "scan->push and push->scan are followed: {followed}");
    assert!(unfollowed >= 2, "main->scan and scan->done are not: {unfollowed}");
}

#[test]
fn editing_stack_carriers_updates_the_shared_shape_even_when_reach_is_unchanged() {
    const DRIVER: &str = r#"defmodule CarrierCaller do
  def scan(<<0, rest::binary>>, stack), do: CarrierPeer.advance(rest, [:frame, :saved | stack])
  def scan(<<1, rest::binary>>, [:frame, :saved | tail]), do: scan(rest, tail)
  def scan(<<>>, []), do: 31
end
def main(), do: CarrierCaller.scan(<<0, 1>>, [])
"#;
    const OPEN: &str = r#"defmodule CarrierPeer do
  def advance(_, _), do: 73
end
"#;
    const CLOSED: &str = r#"defmodule CarrierPeer do
  def advance(rest, stack), do: CarrierCaller.scan(rest, stack)
end
"#;

    let run = |driver: &str, edits: &[&str]| {
        let telemetry = ConfiguredTelemetry::new();
        let functions = FunctionCapture::new();
        functions.install(&telemetry);
        let mut compiler = Compiler2::new(telemetry);
        let submit = |compiler: &mut Compiler2<_>, name: &str, source: &str| {
            compiler.submit_code(CodeSubmission {
                name: Some(name.into()),
                text: source.into(),
            });
        };
        submit(&mut compiler, "carrier_caller.fz", driver);
        submit(&mut compiler, "carrier_peer.fz", edits[0]);
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        let mut results = Vec::new();
        let mut revision = None;
        let mut reachable = None;
        for (index, peer) in edits.iter().enumerate() {
            if index != 0 {
                submit(&mut compiler, "carrier_peer.fz", peer);
            }
            let result = compiler.run_root_interp(root).expect("execute after the carrier edit");
            let world = compiler.world();
            let scan = function_id(&functions, "scan", 2);
            let reach = world.static_reach(scan).expect("a static reach conclusion");
            if let Some(previous) = &reachable {
                assert_eq!(
                    reach, previous,
                    "the peer edit changes back edges within the same reach"
                );
            }
            reachable = Some(reach.clone());
            let fact = crate::compiler2::FactKey::StackFamily(scan);
            let current = world.fact_revision(&fact).expect("a stack shape conclusion");
            if let Some(previous) = revision {
                assert_ne!(current, previous, "the same caller observes each peer edit");
            }
            revision = Some(current);
            results.push((result, world.stack_relations().family(scan).is_some()));
        }
        results
    };

    let edits = [OPEN, CLOSED, OPEN, CLOSED];
    let fresh: Vec<_> = edits.iter().flat_map(|peer| run(DRIVER, &[*peer])).collect();
    let expected = [(73, false), (31, true), (73, false), (31, true)];
    assert_eq!(fresh, expected);
    assert_eq!(run(DRIVER, &edits), expected);

    // Changing a peer's handoff can repair a component without adding a
    // static call. RESET reaches scan again but carries neither argument.
    const RESET: &str = r#"defmodule CarrierPeer do
  def advance(_, _), do: CarrierCaller.scan(<<>>, [])
end
"#;
    let edits = [RESET, CLOSED, RESET, CLOSED];
    let expected = [(31, false), (31, true), (31, false), (31, true)];
    let fresh: Vec<_> = edits.iter().flat_map(|peer| run(DRIVER, &[*peer])).collect();
    assert_eq!(fresh, expected);
    assert_eq!(run(DRIVER, &edits), expected);

    const LOCAL_DRIVER: &str = "def main(), do: CarrierPeer.scan(<<0>>, [])\n";
    const FORWARD: &str = r#"defmodule CarrierPeer do
  def scan(<<0, rest::binary>>, stack), do: scan(rest, stack)
  def scan(<<1, rest::binary>>, [:frame, :saved | tail]), do: scan(rest, tail)
  def scan(<<>>, []), do: 31
  def scan(<<>>, [:frame, :saved]), do: 47
end
"#;
    let push = FORWARD.replace("do: scan(rest, stack)", "do: scan(rest, [:frame, :saved | stack])");
    let edits = [FORWARD, &push, FORWARD, &push];
    let expected = [(31, false), (47, true), (31, false), (47, true)];
    let fresh: Vec<_> = edits.iter().flat_map(|peer| run(LOCAL_DRIVER, &[*peer])).collect();
    assert_eq!(fresh, expected);
    assert_eq!(run(LOCAL_DRIVER, &edits), expected);
}

#[test]
fn shared_frame_push_keeps_the_suffix_of_each_addressed_caller() {
    let source = r#"defmodule SuffixFrames do
  def select(:short), do: :short
  def select(:long), do: :long
  def walk(rest, :restore, stack), do: add_frame(rest, stack)
  def walk(rest, mode, stack) do
    case select(mode) do
      :short -> add_frame(rest, stack)
      :long -> add_frame(rest, [:frame, :saved | stack])
    end
  end

  def add_frame(rest, stack), do: check_frame(rest, [:frame, :saved | stack])
  def check_frame(rest, stack) do
    case rest do
      <<1::1, after_bit::bits>> ->
        case stack do
          [:frame, :saved | tail] -> walk(after_bit, :restore, tail)
          _ -> :invalid
        end
      _ -> finish(stack)
    end
  end
  def finish([:frame, :saved]), do: :short
  def finish([:frame, :saved, :frame, :saved]), do: :long
end

def main(), do: {SuffixFrames.walk(<<128, 0>>, :short, []), SuffixFrames.walk(<<128, 0>>, :long, [])}
"#;
    let tel = ConfiguredTelemetry::new();
    let offers = Rc::new(RefCell::new(Vec::new()));
    let capture = Rc::clone(&offers);
    tel.attach_raw_event2::<World, crate::compiler2::world::JobCompletion, _>(
        &["fz", "compiler2", "activation_inputs", "defined"],
        move |_, _, _, world, completion| {
            let Job::AnalyzeActivation(publisher) = &completion.job else {
                return;
            };
            if world.function_ref(publisher.function).name() != "add_frame" {
                return;
            }
            let Some(inputs) = world.activation_input_alternatives(publisher) else {
                return;
            };
            for target in &completion.activation_input_changed {
                if world.function_ref(target.function).name() != "check_frame" {
                    continue;
                }
                let Some(output) = world
                    .activation_inputs
                    .contribution(world.types(), target, &completion.job)
                else {
                    continue;
                };
                let inputs = inputs
                    .rows()
                    .iter()
                    .map(|row| (row.columns()[0], row.columns()[1]))
                    .collect::<Vec<_>>();
                for row in output.rows() {
                    capture
                        .borrow_mut()
                        .push((publisher.clone(), inputs.clone(), row.columns()[0], row.columns()[1]));
                }
            }
        },
    );
    let mut world = World::new();
    world.submit_code(Some("suffix_calls.fz".into()), source.to_owned());
    world.submit_root(None, "main".to_owned(), 0, ExecutableNeed::Value);
    assert_resolved(
        crate::compiler2::drive::ExecutionContext::new(&mut world, &tel).drive(),
        "the shared push settles for both callers",
    );
    let types = world.types_mut();
    let binary = types.str_t();
    let nil = types.empty_list();
    let frame = types.atom_lit("frame");
    let saved = types.atom_lit("saved");
    let saved_end = types.cons_cell(saved, nil);
    let one_frame = types.cons_cell(frame, saved_end);
    let saved_one = types.cons_cell(saved, one_frame);
    let two_frames = types.cons_cell(frame, saved_one);
    let mut seats = BTreeSet::new();
    for (argument, forbidden, expected) in [(nil, two_frames, one_frame), (one_frame, one_frame, two_frames)] {
        let captures = offers.borrow();
        let mut witnessed = false;
        for (publisher, source, _, result) in captures.iter().filter(|(_, source, rest, _)| {
            *rest == binary
                && !source.is_empty()
                && source
                    .iter()
                    .all(|(rest, stack)| *rest == binary && types.row_column_dominates(stack, &argument))
        }) {
            let Some(seat) = publisher.seat else { continue };
            assert!(seat.supplied.contains(1), "the cycle supplies the stack slot");
            seats.insert(seat.entry);
            witnessed |= !types.is_disjoint(result, &expected);
            assert!(
                types.is_disjoint(result, &forbidden),
                "caller {publisher:?} with source {source:?} offered {}",
                types.display(result)
            );
        }
        assert!(witnessed, "the exact source stack must reach the shared push");
    }
    assert!(seats.len() >= 2, "the exact stacks arrive under separate cycle seats");
}

#[test]
fn shared_frame_push_keeps_both_suffixes_in_one_addressed_row() {
    let source = r#"defmodule AggregateFrames do
  def walk(<<0::1, rest::bits>>, :start, stack), do: add_frame(rest, stack)
  def walk(<<1::1, rest::bits>>, :start, stack), do: add_frame(rest, [:frame, :saved | stack])
  def walk(rest, :restore, stack), do: add_frame(rest, stack)
  def add_frame(rest, stack), do: check_frame(rest, [:frame, :saved | stack])

  def check_frame(rest, stack) do
    case rest do
      <<1::1, after_bit::bits>> ->
        case stack do
          [:frame, :saved | tail] -> walk(after_bit, :restore, tail)
          _ -> :invalid
        end
      _ -> finish(stack)
    end
  end

  def finish([:frame, :saved]), do: :short
  def finish([:frame, :saved, :frame, :saved]), do: :long
  def finish(_), do: :invalid
end

def main(), do: {AggregateFrames.walk(<<64, 0>>, :start, []), AggregateFrames.walk(<<192, 0>>, :start, [])}
"#;
    let (_, answer) = semantic_reachability_for_source("aggregate_push.fz", source, "add_frame", 2);
    assert_eq!(answer, ":long | :short");
}
