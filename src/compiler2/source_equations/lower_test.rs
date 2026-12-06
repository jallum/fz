use super::*;
use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::telemetry::ConfiguredTelemetry;

fn extract_scan(source: &str, arity: usize) -> Vec<Edge> {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("path_join.fz".into()),
        text: source.into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root).unwrap(), 31);
    let world = compiler.world_mut();
    let module = world
        .module_named(&ModuleName::from_atom_name("Elixir.Paths").unwrap())
        .unwrap();
    let Some(NamespaceSymbol::Function(scan)) = world.lookup_module_callable(module, "scan", arity) else {
        panic!("expected the lowered scanner");
    };
    let mut args = vec![Value::Argument(0), Value::Stack(0)];
    if arity == 3 {
        args.push(Value::Argument(2));
    }
    extract(
        world,
        scan,
        &args,
        &BTreeSet::from([scan]),
        &[],
        &mut ProofReads::default(),
    )
    .unwrap()
}

#[test]
fn byte_dispatch_joins_visit_each_recorded_guard_path_once() {
    let edges = extract_scan(
        r#"defmodule Paths do
  def scan(<<0, rest::binary>>, stack), do: scan(rest, [:a, :m | stack])
  def scan(<<2, rest::binary>>, [:a, :m | stack]), do: scan(rest, stack)
  def scan(<<1, rest::binary>>, stack), do: scan(rest, [:b, :n | stack])
  def scan(<<3, rest::binary>>, [:b, :n | stack]), do: scan(rest, stack)
  def scan(<<>>, _), do: 31
end
def main(), do: Paths.scan(<<>>, [])
"#,
        2,
    );
    assert_eq!(
        edges.len(),
        34,
        "identical paths through byte dispatch emit one transfer"
    );
    assert_eq!(edges.iter().map(|edge| edge.site).collect::<BTreeSet<_>>().len(), 4);
    for (index, edge) in edges.iter().enumerate() {
        assert!(!edges[..index].contains(edge), "each full guarded transfer is unique");
    }
}

fn resume_source(repeats: usize) -> String {
    let mut cases = String::new();
    let mut values = Vec::new();
    for i in 0..repeats {
        let byte = i + 32;
        cases.push_str(&format!(
            "    v{i} = case byte do\n      {byte} -> :ok\n      _ -> :ok\n    end\n"
        ));
        values.push(format!("v{i}"));
    }
    let values = values.join(", ");
    format!(
        r#"defmodule Paths do
  def scan(<<0, byte, rest::binary>>, stack, _) do
{cases}    keep({{{values}}})
    marker = case byte do
      32 -> :on
      _ -> :off
    end
    check = case stack do
      [] -> :ok
      _ -> :ok
    end
    keep(check)
    scan(rest, [:a, :m | stack], marker)
  end
  def scan(<<2, rest::binary>>, [:a, :m | stack], marker), do: scan(rest, stack, marker)
  def scan(<<1, rest::binary>>, stack, marker), do: scan(rest, [:b, :n | stack], marker)
  def scan(<<3, rest::binary>>, [:b, :n | stack], marker), do: scan(rest, stack, marker)
  def scan(<<>>, _, _), do: 31
  def keep(_), do: :ok
end
def main(), do: Paths.scan(<<>>, [], :initial)
"#
    )
}

#[test]
fn delivered_joins_share_only_equal_live_values_and_guards() {
    let few = extract_scan(&resume_source(2), 3);
    let many = extract_scan(&resume_source(12), 3);
    assert_eq!(many.len(), few.len(), "extra equal resumes cannot multiply transfers");
    let push_products = |edges: &[Edge]| {
        edges
            .iter()
            .filter_map(|edge| {
                let Value::Literal(GroundValue::Atom(marker)) = &edge.operands[2] else {
                    return None;
                };
                let branch = edge.tests.iter().find_map(|guard| match guard {
                    Guard(Value::Stack(0), Region::List(ListRegion::Empty), pass) => Some(*pass),
                    _ => None,
                })?;
                Some((marker.clone(), branch))
            })
            .collect::<BTreeSet<_>>()
    };
    let expected = BTreeSet::from([
        ("on".to_owned(), true),
        ("on".to_owned(), false),
        ("off".to_owned(), true),
        ("off".to_owned(), false),
    ]);
    assert_eq!(push_products(&few), expected);
    assert_eq!(push_products(&many), expected);
}
