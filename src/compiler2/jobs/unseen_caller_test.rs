use super::super::super::drive_harness::Drive;
use super::super::super::dump::DumpStage;
use super::super::super::semantic::UnseenCaller;
use super::super::super::world::World;

/// How many callables a settled program builds that an unseen caller may
/// enter, and how many it was asked about.
fn found(source: &str) -> (usize, usize) {
    let settled = Drive::source("unseen_caller.fz", source).dump_stage(DumpStage::Backend);
    let answers = answers(settled.world());
    let entered = answers
        .iter()
        .filter(|answer| ***answer == UnseenCaller::MayEnter)
        .count();
    (entered, answers.len())
}

fn answers(world: &World) -> Vec<&UnseenCaller> {
    world
        .runtime_demand_facts()
        .flat_map(|(owner, demand)| demand.callable_flows.iter().map(move |(value, _)| (owner, value)))
        .filter_map(|(owner, value)| {
            world.unseen_caller(&super::CallableConstructionKey {
                owner: owner.clone(),
                value,
            })
        })
        .collect()
}

/// The argument types of every call in view that was found for the one
/// callable `body` builds.
fn calls_in_view(body: &str) -> Vec<String> {
    let source = with_helpers(body);
    let settled = Drive::source("unseen_caller.fz", &source).dump_stage(DumpStage::Backend);
    let world = settled.world();
    let [UnseenCaller::OnlyInView(calls)] = answers(world)[..] else {
        panic!("one callable, entered only by calls in view: {:?}", answers(world));
    };
    let mut shown = calls
        .iter()
        .map(|call| {
            let inputs = call.inputs.iter().map(|ty| world.display_type(ty)).collect::<Vec<_>>();
            inputs.join(", ")
        })
        .collect::<Vec<_>>();
    shown.sort();
    shown
}

/// A callable is entered with what each call passes it, however it got there.
/// A type only one of the calls passes does not stand for the others.
#[test]
fn every_call_in_view_says_what_it_passes() {
    for (way, body, expected) in [
        (
            "called here and out of a list",
            "h = fn x -> x end\n  dbg(h.(1))\n  [g | _] = [h]\n  dbg(g.(:a))",
            vec![":a", "int"],
        ),
        (
            "called here and out of a map",
            "h = fn x -> x end\n  dbg(h.(1))\n  m = %{k: h}\n  dbg(m.k.(2.5))",
            vec!["float", "int"],
        ),
    ] {
        assert_eq!(calls_in_view(body), expected, "{way}");
    }
}

/// An entry that takes any integer or atom also takes an integer, so the
/// narrower call asks for no entry of its own.
#[test]
fn a_call_a_wider_call_covers_asks_for_nothing() {
    let body = "h = fn x -> x end\n  [g | _] = [h]\n  dbg(g.(1))\n  dbg(g.(one_or_atom(self())))";
    assert_eq!(calls_in_view(body).len(), 1);
}

/// However the closure gets to a caller nobody sees, the walk finds it, in
/// every executable that builds it: one that returns its list and one that
/// writes it into its caller's cell.
#[test]
fn every_way_out_of_the_program_is_found() {
    let ways = [
        ("a message", "send(self(), fn f -> f.(1) end)"),
        ("a tuple in a message", "send(self(), {:job, fn f -> f.(1) end})"),
        ("a list in a message", "send(self(), [fn f -> f.(1) end])"),
        ("a map in a message", "send(self(), %{run: fn f -> f.(1) end})"),
        ("a message another function sends", "post([fn f -> f.(1) end])"),
        ("a list built on the way", "send(self(), jobs([1, 2]))"),
        ("a reason to exit", "exit(fn f -> f.(1) end)"),
        (
            "a reason for another process",
            "Process.exit(self(), fn f -> f.(1) end)",
        ),
        ("a thrown value", "throw(fn f -> f.(1) end)"),
        ("an error's reason", ":erlang.error(fn f -> f.(1) end)"),
        ("too many arguments", "h = fn f -> f.(1) end\n  h.(1, 2)"),
        (
            "a value no clause matches",
            "case {self(), fn f -> f.(1) end} do {:never, _} -> :ok end",
        ),
        (
            "an argument of a received closure",
            "receive do g -> g.(fn f -> f.(1) end) end",
        ),
        (
            "a map an extern built",
            "send(self(), :maps.from_list([{:run, fn f -> f.(1) end}]))",
        ),
        (
            "a tuple an extern changed",
            "send(self(), put_elem({:job, nil}, 1, fn f -> f.(1) end))",
        ),
        (
            "a call here that cannot tell which function it has",
            "g = Map.get(:maps.from_list([{:run, fn f -> f.(1) end}]), :run)\n  dbg(g.(fn x -> x end))",
        ),
        ("an extern that does not say it borrows", "keep(fn f -> f.(1) end)"),
        ("a function named, not written", "send(self(), &post/1)"),
        (
            "a second caller's return",
            "a = pick(1)\n  dbg(a.(2))\n  send(self(), pick(3))",
        ),
    ];
    let missed = ways
        .iter()
        .filter(|(_, handed)| {
            let (entered, asked) = found(&with_helpers(handed));
            entered == 0 || entered < asked
        })
        .map(|(way, _)| *way)
        .collect::<Vec<_>>();
    assert!(
        missed.is_empty(),
        "an unseen caller may enter, and was not found: {missed:?}"
    );
}

/// Two callables leave here: the one sent, and the one its caller gets back.
#[test]
fn what_an_entered_callable_returns_or_captures_leaves_with_it() {
    for (way, handed) in [
        ("returned", "send(self(), fn 0 -> fn f -> f.(1) end end)"),
        (
            "captured and returned",
            "h = fn f -> f.(1) end\n  send(self(), fn 0 -> h end)",
        ),
        (
            "captured and sent",
            "h = fn f -> f.(1) end\n  send(self(), fn 0 -> send(self(), h) end)",
        ),
    ] {
        assert_eq!(found(&with_helpers(handed)).0, 2, "{way}");
    }
}

/// Every caller of these is in the program, so nothing is found, and a capture
/// an entered callable only calls does not leave with it.
#[test]
fn a_callable_the_program_keeps_is_not_found() {
    for (kind, body, leaving) in [
        ("called here", "h = fn f -> f.(1) end\n  dbg(h.(fn x -> x end))", 0),
        ("counted by a function here", "dbg(count([fn f -> f.(1) end], 0))", 0),
        ("lent to an extern that says it borrows", "look(fn f -> f.(1) end)", 0),
        ("counted by an extern", "dbg(length([fn f -> f.(1) end]))", 0),
        ("shown", "dbg(inspect(fn f -> f.(1) end))", 0),
        (
            "put in a map by an extern",
            "m = Map.put(%{}, :run, fn f -> f.(1) end)\n  dbg(map_size(m))",
            0,
        ),
        (
            "beside a message of data",
            "h = fn x -> x end\n  send(self(), {:n, h.(1)})",
            0,
        ),
        ("returned to a caller that calls it", "a = pick(1)\n  dbg(a.(2))", 0),
        (
            "captured and called",
            "h = fn x -> x + 1 end\n  send(self(), fn 0 -> h.(1) end)",
            1,
        ),
    ] {
        assert_eq!(found(&with_helpers(body)).0, leaving, "{kind}");
    }
}

fn with_helpers(body: &str) -> String {
    format!(
        "extern \"C\" defp c_keep(stored_value) :: integer\n\
         extern \"C\" defp c_look(stored_value) :: integer, borrows: true\n\
         def keep(x), do: c_keep(x)\n\
         def look(x), do: c_look(x)\n\
         def post(job), do: send(self(), job)\n\
         def pick(n), do: fn (x) -> x + n end\n\
         def count([], n), do: n\n\
         def count([_ | rest], n), do: count(rest, n + 1)\n\
         def jobs([]), do: []\n\
         def jobs([n | rest]), do: [fn f -> f.(n) end | jobs(rest)]\n\
         def one_or_atom(x) when is_pid(x), do: 1\n\
         def one_or_atom(_), do: :b\n\
         def main() do\n  {body}\nend\n"
    )
}
