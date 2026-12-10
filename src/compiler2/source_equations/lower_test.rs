use super::*;
use crate::compiler2::drive_harness::{FunctionCapture, assert_resolved, function_id};
use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, Job, RootSubmission};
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
    let mut args = vec![Value::Argument(ArgumentSlot(0)), Value::Stack(CellIndex(0))];
    if arity == 3 {
        args.push(Value::Argument(ArgumentSlot(2)));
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
                    Guard(Value::Stack(CellIndex(0)), Region::List(ListRegion::Empty), pass) => Some(*pass),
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

#[test]
fn arrivals_can_lose_the_literal_while_preserving_or_losing_its_type() {
    let world = &mut World::new();
    let mut fact = ArgumentFact::of(world, &Value::Literal(GroundValue::Int(1)), &[]);
    let next = ArgumentFact::of(world, &Value::Literal(GroundValue::Int(2)), &[]);
    assert!(fact.add_arrival(next));
    assert_eq!(fact.literal, None);
    assert_eq!(fact.scalar, Some(world.types_mut().int()));

    let inherited = ArgumentFact::of(world, &Value::Argument(ArgumentSlot(0)), std::slice::from_ref(&fact));
    assert!(!fact.add_arrival(inherited));
    let unrelated = ArgumentFact::of(world, &Value::Literal(GroundValue::Atom("done".into())), &[]);
    assert!(fact.add_arrival(unrelated));
    assert_eq!(fact.scalar, None);
}

#[test]
fn a_user_bound_function_does_not_inherit_library_primitive_semantics() {
    let telemetry = ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&telemetry);
    let mut compiler = Compiler2::new(telemetry);
    let source = compiler.submit_code(CodeSubmission {
        name: Some("local-reverse.fz".into()),
        text: "def reverse(_value), do: :user_defined".into(),
    });
    assert_resolved(compiler.drive(), "source indexing");
    compiler.demand(Job::ScopeCode(source));
    assert_resolved(compiler.drive(), "function scope");
    let reverse = function_id(&functions, "reverse", 1);
    let world = compiler.world_mut();
    assert!(world.function_source(reverse).is_some());
    let mut reads = ProofReads::default();
    assert!(builtin_name(world, reverse, &mut reads).is_none());
    assert_eq!(
        call_result(reverse, &[Value::Empty], &[], world, &mut reads),
        Some(Value::Opaque)
    );
    assert_eq!(reads.facts().collect::<Vec<_>>(), [FactKey::FunctionSource(reverse)]);
}

#[test]
fn a_settled_nullary_constant_can_supply_a_scalar_operand() {
    let telemetry = ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&telemetry);
    let mut compiler = Compiler2::new(telemetry);
    let source = compiler.submit_code(CodeSubmission {
        name: Some("constant-operand.fz".into()),
        text: "def constant_key(), do: :key\ndef computed_key(), do: constant_key()".into(),
    });
    assert_resolved(compiler.drive(), "source indexing");
    compiler.demand(Job::ScopeCode(source));
    assert_resolved(compiler.drive(), "function scope");
    let constant = function_id(&functions, "constant_key", 0);
    let computed = function_id(&functions, "computed_key", 0);
    let mut reads = ProofReads::default();
    assert_eq!(constant_helper(compiler.world_mut(), constant, &mut reads), None);
    assert_eq!(reads.facts().collect::<Vec<_>>(), [FactKey::LoweredBody(constant)]);
    compiler.demand(Job::LowerFunction(constant));
    compiler.demand(Job::LowerFunction(computed));
    assert_resolved(compiler.drive(), "helper body lowering");
    let world = compiler.world_mut();
    assert_eq!(
        call_result(constant, &[], &[], world, &mut reads),
        Some(Value::Literal(GroundValue::Atom("key".into())))
    );
    assert_eq!(call_result(computed, &[], &[], world, &mut reads), Some(Value::Opaque));
}

/// A library call's result kind is read from the callee's contract. The
/// lowering keeps no table of its own for the binary conversions.
#[test]
fn a_binary_conversion_takes_its_result_kind_from_its_contract() {
    let telemetry = ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&telemetry);
    let mut compiler = Compiler2::new(telemetry);
    compiler.submit_code(CodeSubmission {
        name: Some("conversion.fz".into()),
        text: "def main(), do: :erlang.binary_to_integer(\"12\")".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root).unwrap(), 12);
    let conversion = function_id(&functions, "binary_to_integer", 1);
    let world = compiler.world_mut();
    let (binary, int) = (world.types_mut().str_t(), world.types_mut().int());
    let mut reads = ProofReads::default();
    assert_eq!(
        call_result(conversion, &[Value::Kind(binary)], &[], world, &mut reads),
        Some(Value::Kind(int))
    );
    assert!(
        reads.facts().any(|fact| fact == FactKey::FunctionContract(conversion)),
        "the answer is the contract's, so the contract is among the facts read"
    );
}

#[test]
fn a_missing_dynamic_module_interface_is_recorded_before_declining() {
    let mut world = World::new();
    let atom = "source_equations_missing_module";
    let name = ModuleName::from_atom_name(atom).unwrap();
    assert!(world.module_named(&name).is_none());
    let value = ValueId::from_u32(0);
    let mut env = ValueMap::with_capacity(1);
    env.insert(value, Value::Literal(GroundValue::Atom(atom.into())));
    let callee = DirectCallee::ModuleValue {
        module: value,
        function: "reverse".into(),
    };
    let mut reads = ProofReads::default();
    assert_eq!(
        fixed_callee(&mut world, &callee, &env, 1, &mut reads),
        Err(StackProofFailure::ModuleInterfaceUnsettled)
    );
    let module = world
        .module_named(&name)
        .expect("the missing interface has its own stable address");
    assert_eq!(reads.facts().collect::<Vec<_>>(), [FactKey::ModuleInterface(module)]);
}

#[test]
fn an_unresolved_callable_does_not_complete_a_transfer() {
    assert!(closure_callee(Value::Opaque, 1).is_err());
    assert_eq!(closure_callee(Value::Empty, 1), Ok(None));
}
