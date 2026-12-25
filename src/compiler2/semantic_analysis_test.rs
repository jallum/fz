use crate::fast_hash::HashSet;

use super::drive_harness::{CallsiteCapture, FunctionCapture, assert_resolved, function_id, module_name};
use super::{CallSiteSummary, ExecutableNeed, FactKey, FunctionId, Job, PathResult, RootId, SelectedCallee, World};
use crate::telemetry::ConfiguredTelemetry;

/// fz-hwn.19.2.4.12: a `defimpl` nested in a module the program never reaches by
/// name (`Mini`) used to be dropped — `DefineModule` is demand-gated, nothing
/// referenced `Mini`, so its impl never registered into `Susp`'s dispatch. The
/// `Susp.run([..])` call then found an empty dispatch and waited forever on the
/// *receiver type's* module (`List`), which never grows a `Susp` arm. Activation
/// analysis and provider definition livelocked.
///
/// The provider index fixes this: scope time records "Mini provides Susp-for-List"
/// as resolved ids, and the protocol call demands `DefineModule(Mini)` — the real
/// provider — so the impl registers and the closure settles.
/// `drive_backend_product_to_settlement`'s bound trips if it ever spins again.
///
/// Scoped to the closure. fz-hwn.19.2.4.15 proves this shape drives on through
/// transport: the captured `f`'s direct-call surface is now propagated to `run`'s
/// runtime demand (see
/// `compiler2_transport_plan_proves_protocol_dispatched_escaped_continuation_capture_surface`),
/// distinct from the reduce-shaped fz-hwn.19.2.4.9.
#[test]
fn compiler2_protocol_dispatched_escaped_continuation_closes_captured_callable() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("protocol_escaped_continuation.fz".to_string()),
        r#"
defprotocol Susp do
  @spec run(t(a), (a -> b)) :: (-> b)
  def run(coll, f)
end

defmodule Mini do
  defimpl Susp, for: List do
    def run(_list, f), do: (fn () -> f.(1) end)
  end
end

def make(f), do: Susp.run([1, 2, 3], f)
def main(), do: make(fn x -> x + 1 end)
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "protocol-dispatched escaped continuation should close its captured callable activation",
    );
}

/// fz-hwn.19.2.4.16.1: a `defimpl Susp, for: List` lexically nested in `Mini` is
/// owned by its typed protocol/target pair. Dispatch on a `List` receiver demands
/// exactly that impl through `DefineModule(impl_module)`, never the lexical host
/// `Mini`: the impl is the unit of demand, not the module it happens to sit inside.
#[test]
fn compiler2_protocol_impl_resolves_to_owned_module_not_host() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("impl_owned_module.fz".to_string()),
        r#"
defprotocol Greet do
  @spec hello(t(a)) :: a
  def hello(x)
end

defmodule Mini do
  defimpl Greet, for: List do
    def hello(list), do: list
  end
end

def main(), do: Greet.hello([1, 2, 3])
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "nested defimpl should resolve via its owned module",
    );

    let protocol = world.reference_module(module_name("Greet"));
    let target = world.reference_module(module_name("List"));
    let impl_module = world.reference_protocol_impl_module(protocol, target);
    let host_module = world.reference_module(module_name("Mini"));
    assert!(
        world.fact_is_settled(&FactKey::ModuleDefined(impl_module)),
        "the hoisted impl module `Greet.List` should be defined to resolve the call"
    );
    assert!(
        !world.has_fact(&FactKey::ModuleDefined(host_module)),
        "the lexical host `Mini` must never be defined — the impl is the unit of demand, not its host"
    );
}

/// A protocol impl-target classification must come from the `StructDefined`
/// fact, not from matching the target module's last name segment against the
/// compiler's built-in ground value families. `Shadow.List` is a genuine
/// struct whose *last segment* happens to collide with the built-in `List`
/// family name. A string-driven classifier (matching `"List"` before ever
/// checking for a struct) would misclassify this target as "list of any":
/// the receiver (a `Shadow.List` struct) would then never overlap the
/// (wrong) list-shaped target type, `Peek.first` would never find a
/// matching arm, and `main` would never settle. The fact-backed classifier
/// checks `StructDefined(Shadow.List)` first, so the struct's typed `ModuleId`
/// and declared fields reach dispatch together in one tagged record,
/// and `l.head`'s field access resolves to the declared `integer` — not
/// `any`.
#[test]
fn compiler2_protocol_impl_target_struct_is_not_classified_by_last_segment_name() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("impl_target_struct_not_stringly.fz".to_string()),
        r#"
defprotocol Peek do
  @spec first(t(a)) :: a
  def first(x)
end

defmodule Shadow do
  defmodule List do
    defstruct [:head, :tail]
    @type t :: %List{head: integer, tail: integer}

    def new(head, tail), do: %List{head: head, tail: tail}
  end

  defimpl Peek, for: List do
    def first(l), do: l.head
  end
end

def main(), do: Peek.first(Shadow.List.new(1, 2))
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "a struct target whose last segment shadows a built-in family name should still \
         dispatch: fact-backed classification must not misroute it to the built-in list shape",
    );

    let global_list = world.reference_module(module_name("List"));
    let shadow_list = world.reference_module(module_name("Shadow.List"));
    assert_ne!(
        global_list, shadow_list,
        "the nested struct and the built-in runtime List module must be distinct identities"
    );

    let protocol = world.reference_module(module_name("Peek"));
    let dispatch = world
        .protocol_dispatch(protocol)
        .expect("Peek should publish a dispatch fact for its single defimpl");
    assert_eq!(
        dispatch.arms.len(),
        1,
        "one defimpl should contribute exactly one dispatch arm"
    );
    assert_eq!(
        dispatch.arms[0].target, shadow_list,
        "the impl target should resolve to the nested Shadow.List struct module, not the built-in List"
    );

    let main_function = world.root_function(root);
    let main_activation = super::identity::ActivationKey::from_inputs(root, main_function, &[], world.types_mut());
    let main_return = world
        .activation_return(&main_activation)
        .and_then(PathResult::value_so_far)
        .expect("main/0 should have a settled return type before backend packaging");
    assert!(
        world.types().is_integer(&main_return),
        "Peek.first(l) should resolve through Shadow.List's declared struct field types and \
         return the `head` field's declared `integer` type, not `any`; main/0 returned `{}`",
        world.types().display(&main_return),
    );
}

/// A protocol impl target forward-referenced before its `defstruct` settles must
/// reclassify from nominal to struct once `StructDefined` publishes — the
/// classifier's dependency on the struct fact is registered even when the fact
/// is absent at read time, so a later publication re-wakes and re-types it.
///
/// This is the out-of-order sibling of the same-order shadow test above, and it
/// is the one that pins the *subscription*. The classification of `for: Boxy`
/// DEPENDS on whether `Boxy` is a struct: a classifier that recorded the
/// `StructDefined(Boxy)` dependency only in the branch where the struct is
/// already defined would leave a forward-referenced target permanently
/// mis-typed — nothing would re-wake the reader that concluded on the absent
/// fact. The construction forces exactly that ordering:
///
/// * `main(x)` dispatches `Peek.first(x)` on its `any` parameter. The callback
///   `first(b), do: b` returns the intersected receiver unchanged, so `main`'s
///   settled return type retains the impl target's typed identity.
/// * `Boxy` is forward-referenced only as the impl target in unit 1, and its
///   `defstruct` lands in a second unit pulled by an unrelated `probe` root.
///
/// So `main` resolves in *both* drives, and the observable is the typed struct
/// module retained by its return after `Boxy` settles. A struct is one tagged
/// record leaf, disjoint from a plain map even when their fields agree; probing
/// it by intersecting with `%{val: any}` would incorrectly demand that the tag
/// and fields be independent union summands.
///
/// Non-vacuous: against a classifier that pushed `StructDefined(Boxy)` only in
/// the struct-present branch, `main`'s drive-1 conclusion (nominal target,
/// no typed struct module) records no subscription on `StructDefined(Boxy)`,
/// so drive 2's publication has no subscriber to re-wake and the final typed
/// module assertion fails.
/// `ProtocolImplProviders(Peek)` is settled in drive 1 and unchanged in drive 2,
/// so it is not an alternate re-wake path.
#[test]
fn compiler2_forward_referenced_struct_impl_target_reclassifies_when_structdefined_lands() {
    use super::super::types::MapKey;

    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    let mut sessions = super::pull::ProductSessions::default();

    // A same-shaped plain-map probe remains disjoint before and after the
    // struct definition. This guards the atomic tag+fields representation while
    // typed schema extraction below observes reclassification.
    let any = world.types_mut().any();
    let map_probe = world.types_mut().map_literal(&[(MapKey::Atom("val".to_string()), any)]);

    // Unit 1: the protocol, its impl for a not-yet-defined `Boxy`, and a caller
    // that dispatches on its own `any` parameter — nothing here defines `Boxy`.
    world.submit_code(
        Some("forward_ref_impl.fz".to_string()),
        r#"
defprotocol Peek do
  @spec first(t(a)) :: a
  def first(x)
end

defimpl Peek, for: Boxy do
  def first(b), do: b
end

def main(x), do: Peek.first(x)
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 1, ExecutableNeed::Value);
    assert_resolved(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        "drive 1: the protocol and caller settle even though Boxy's defstruct has not landed",
    );

    let main_function = world.root_function(root);
    let main_activation = super::identity::ActivationKey::from_inputs(root, main_function, &[any], world.types_mut());
    let drive1_return = world
        .activation_return(&main_activation)
        .and_then(PathResult::value_so_far)
        .expect("drive 1: main resolves — the any receiver matches the nominal impl target");
    let drive1_map_overlap = world.types_mut().intersect(drive1_return, map_probe);
    assert!(
        world.types().is_empty(&drive1_map_overlap),
        "drive 1: Boxy is only forward-referenced, so its impl target is the opaque nominal tag \
         and remains disjoint from a plain map, got `{}`",
        world.types().display(&drive1_return),
    );
    assert!(world.types().struct_modules([drive1_return]).is_empty());

    // Unit 2: `Boxy`'s real definition (defstruct + declared field types), pulled
    // into the program by an unrelated root that calls one of its functions —
    // this is the independent event that publishes `StructDefined(Boxy)`.
    world.submit_code(
        Some("boxy_defstruct.fz".to_string()),
        r#"
defmodule Boxy do
  defstruct [:val]
  @type t :: %Boxy{val: integer}

  def ident(x), do: x
end

def probe(), do: Boxy.ident(1)
"#
        .to_string(),
    );
    world.submit_root(None, "probe".to_string(), 0, ExecutableNeed::Value);
    assert_resolved(
        super::drive::ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        "drive 2: defining Boxy publishes StructDefined(Boxy), which must re-wake main's classifier",
    );

    let drive2_return = world
        .activation_return(&main_activation)
        .and_then(PathResult::value_so_far)
        .expect("drive 2: main still resolves after Boxy is defined");
    let drive2_map_overlap = world.types_mut().intersect(drive2_return, map_probe);
    assert!(
        world.types().is_empty(&drive2_map_overlap),
        "a struct is no map that names no module, whatever fields the two share"
    );
    assert_eq!(
        world.types().struct_modules([drive2_return]),
        [module_name("Boxy")].into_iter().collect(),
        "drive 2: the standing StructDefined(Boxy) subscription must have re-woken main's analysis, \
         reclassifying the impl target from an opaque nominal to the typed tagged-record identity",
    );
}

/// Source of a program whose protocol `Peek` has one impl, for the struct `Box`
/// that declares `@type t :: %Box{v: integer}` and a `new/1` spec naming it.
/// `main_body` is the body of `main`; the callback hands its receiver back, so a
/// call's return is the impl target intersected with the receiver.
fn peek_box_program(main_params: &str, main_body: &str) -> String {
    format!(
        r#"
defprotocol Peek do
  @spec first(t(a)) :: a
  def first(x)
end

defmodule Box do
  defstruct [:v]
  @type t :: %Box{{v: integer}}
  @spec new(integer) :: t
  def new(v), do: %Box{{v: v}}
end

defimpl Peek, for: Box do
  def first(b), do: b
end

def main({main_params}) do
  {main_body}
end
"#
    )
}

/// The display of what `main` returns once the program settles, with `main`
/// called at `arity` on `any` arguments.
fn main_return_display(source: String, arity: usize) -> Option<String> {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(Some("impl_target.fz".to_string()), source);
    let root = world.submit_root(None, "main".to_string(), arity, ExecutableNeed::Value);
    drive_backend_product_to_settlement(&mut world, &tel, root, "the impl target settles");
    let any = world.types_mut().any();
    let main_function = world.root_function(root);
    let args = vec![any; arity];
    let main_activation = super::identity::ActivationKey::from_inputs(root, main_function, &args, world.types_mut());
    let returned = world.activation_return(&main_activation)?.value_so_far()?;
    Some(world.types().display(&returned))
}

/// An impl target's type is the same whichever job asked for it first.
///
/// `Box` declares `@type t :: %Box{v: integer}`. In one program nothing but the
/// protocol call needs `t` (the struct literal names `Box` without it); in the
/// other `Box.new/1`'s spec derives it first. The impl target is chosen by the
/// struct's name, so both programs type it alike.
#[test]
fn an_impl_target_is_the_same_whether_or_not_its_type_t_was_demanded_elsewhere() {
    let seen = |prelude: &str| {
        main_return_display(peek_box_program("x", &format!("{prelude}\n  Peek.first(x)")), 1)
            .expect("main resolves: an `any` receiver overlaps the impl target")
    };
    let cold = seen("_b = %Box{v: 1}");
    let warm = seen("_b = Box.new(1)");
    assert_eq!(
        cold, warm,
        "the impl target must not depend on whether `Box.t` was derived before the dispatch asked"
    );
}

/// `@type t` documents a struct; it does not prove what a value's fields hold.
/// A `Box` whose `v` is a string is still a `Box`, so it reaches `Box`'s impl
/// even though `t` declares `v: integer`.
#[test]
fn a_struct_value_whose_field_does_not_fit_the_declared_t_still_reaches_the_structs_impl() {
    let returned = main_return_display(
        peek_box_program("", "_b = Box.new(1)\n  Peek.first(%Box{v: \"text\"})"),
        0,
    )
    .expect("main resolves: the impl is chosen by the struct's name");
    assert!(
        returned.contains("Box") && returned.contains("binary"),
        "the call returns the string-fielded Box through the impl, got `{returned}`"
    );
}

/// fz-hwn.19.2.4.16.3: a `defimpl` co-located with its `defprotocol` at file root
/// (no enclosing module) registers its typed owner pair when the file is scoped —
/// the same path a runtime protocol file takes when its protocol is referenced.
/// This is what lets a built-in impl ride in on its protocol's reference (T4),
/// dissolving the "scan the receiver type's module" convention.
#[test]
fn compiler2_root_colocated_protocol_impl_registers_on_scope() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("colocated_impl.fz".to_string()),
        r#"
defprotocol Greet do
  @spec hello(t(a)) :: a
  def hello(x)
end

defimpl Greet, for: List do
  def hello(list), do: list
end

def main(), do: Greet.hello([1, 2, 3])
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "co-located defimpl should resolve via its owned module",
    );

    let protocol = world.reference_module(module_name("Greet"));
    let target = world.reference_module(module_name("List"));
    let impl_module = world.reference_protocol_impl_module(protocol, target);
    assert!(
        world.fact_is_settled(&FactKey::ModuleDefined(impl_module)),
        "a defimpl co-located with its protocol should register its typed owner and resolve the call"
    );
}

/// fz-hwn.19.2.4.11 (semantic root): a closure call to a *captured* callable
/// must return the callable's resolved result type, not blanket `any`.
///
/// `wrap(g)` returns `fn (a, b) -> g.(a, b) end`. Once captured, `g`'s type
/// erases its closure identity to the bare arrow `(α0, α1) -> α2`. When the
/// wrapper is later called with concrete `int` arguments, the closure call
/// `g.(a, b)` *does* resolve to the captured lambda and its callsite summary
/// settles to `int` — but `resolve_closure_call` discarded the resolved arrow's
/// declared return and answered the earned-`any` dynamic edge for the surface
/// clause. That stale `any` is the wrapper's return, and it cascades: `apply`
/// returns `any`, then `main` returns `any`, and the whole reduce family
/// (fold_capture_closure, operator-ref reduce) collapses to `Ty(any)` transport
/// lanes / native fatals downstream.
///
/// This is the minimal, transport-free reproduction: at fixpoint the
/// root activation's return must be `int`. The `--dump activations` view of this
/// shape shows the contradiction directly — the wrapper's sole callsite reads
/// `=> int` while its activation reads `return: any`.
#[test]
fn compiler2_captured_callable_closure_call_keeps_resolved_return() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("captured_callable_return.fz".to_string()),
        r#"
def apply(f, x, y), do: f.(x, y)
def wrap(g), do: (fn (a, b) -> g.(a, b) end)
def main(), do: apply(wrap(fn (x, y) -> x + y end), 1, 2)
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "captured-callable closure call should close semantic analysis",
    );

    let main_function = world.root_function(root);
    let main_activation = super::identity::ActivationKey::from_inputs(root, main_function, &[], world.types_mut());
    let main_return = world
        .activation_return(&main_activation)
        .and_then(PathResult::value_so_far)
        .expect("main/0 should have a settled return type before backend packaging");
    assert!(
        world.types().is_integer(&main_return),
        "a captured callable resolved to an int-returning lambda must keep its int \
         result through the wrapper; main/0 returned `{}` instead of `int`",
        world.types().display(&main_return),
    );
}

/// The provider index is reference-not-pull: an unused `defimpl` records its
/// provider mapping at scope time but must not drag the protocol or the
/// providing module into the program. A root that never dispatches `Susp`
/// closes, and neither `Mini` (the provider) nor the protocol impl is ever
/// defined — cold stays cold.
#[test]
fn compiler2_unused_protocol_impl_stays_cold() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("unused_protocol_impl.fz".to_string()),
        r#"
defprotocol Susp do
  @spec run(t(a)) :: integer
  def run(coll)
end

defmodule Mini do
  defimpl Susp, for: List do
    def run(_list), do: 0
  end
end

def main(), do: 1
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "a program with an unused `defimpl` must still close",
    );
    let mini = world.reference_module(module_name("Mini"));
    assert!(
        world.module_defined_revision(mini).is_none(),
        "an unused `defimpl`'s provider module must stay cold — never defined"
    );
}

/// Drives the root's reachable activation set to settlement through the backend
/// product. A resolved drive proves every reachable analysis converged before
/// packaging.
fn drive_backend_product_to_settlement(world: &mut World, tel: &ConfiguredTelemetry, root: RootId, message: &str) {
    let mut sessions = super::pull::ProductSessions::default();
    super::product_drive::drive_retained_root_backend_product(world, tel, &mut sessions, root, None)
        .unwrap_or_else(|error| panic!("{message}: {error}"));
}

fn summary_has_function(summary: &CallSiteSummary, function: FunctionId) -> bool {
    summary
        .targets
        .iter()
        .any(|target| target.callee == SelectedCallee::Function(function))
}

/// Both calls use the same recursive activation and reach the same clause.
/// Each caller should still see only the answer supported by its input.
#[test]
fn a_shared_recursive_activation_answers_each_call_from_its_own_inputs() {
    let tel = ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&tel);
    let callsites = CallsiteCapture::new();
    callsites.install(&tel);
    let mut world = World::new();
    world.submit_code(
        Some("guarded_call_answers.fz".to_string()),
        r#"
defmodule Seat do
  def drive(:entry, box), do: {args(nil, box), args([:item], box)}
  def drive(_, _), do: :stop

  def args(value, box) do
    drive(:stop, box)
    {value, box}
  end
end

def main(), do: Seat.drive(:entry, {:box})
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    drive_backend_product_to_settlement(&mut world, &tel, root, "both calls should settle");

    let drive = function_id(&functions, "drive", 2);
    let args = function_id(&functions, "args", 2);
    let mut calls = crate::fast_hash::HashMap::default();
    for record in callsites.all() {
        if record.key.activation.function == drive && summary_has_function(&record.summary, args) {
            calls.insert(record.key, record.summary);
        }
    }
    assert_eq!(calls.len(), 2, "drive/2 must publish both calls");
    let types = world.types_mut();
    let nil = types.nil();
    let item = types.atom_lit("item");
    let empty = types.empty_list();
    let list = types.cons(item, empty);
    let boxed = types.atom_lit("box");
    let boxed = types.tuple(&[boxed]);
    let expected = [nil, list].map(|input| (input, types.tuple(&[input, boxed])));

    let [nil_call, list_call] = expected.map(|(input, _)| {
        calls
            .values()
            .find(|summary| {
                let [target] = summary.targets.as_slice() else {
                    return false;
                };
                let actual = target.surface_inputs[0];
                types.is_equivalent(&actual, &input)
            })
            .unwrap_or_else(|| panic!("expected a call passing {}", types.display(&input)))
    });
    let activation = nil_call.targets[0].activation.as_ref().expect("args/2 is analysed");
    assert_eq!(
        list_call.targets[0].activation.as_ref(),
        Some(activation),
        "the two calls must share an activation"
    );
    for (call, (input, expected)) in [nil_call, list_call].into_iter().zip(expected) {
        let actual = call.return_ty.value_so_far().expect("the call should have an answer");
        assert!(
            types.is_equivalent(&actual, &expected),
            "args/2 called with {} should answer {}, got {}",
            types.display(&input),
            types.display(&expected),
            types.display(&actual)
        );
    }
}

#[test]
fn a_traversal_can_finish_after_the_return_guard_it_read_is_replaced() {
    use super::drive_harness::Drive;
    use super::dump::DumpStage;

    let source = r#"
defmodule Main do
  def main() do
    call = {{:., [], [:mod, :fun]}, [], [{:x, [], nil}]}
    log = fn node, acc -> {node, [node | acc]} end
    {_, post_order} = Macro.postwalk(call, [], log)
    Enum.each(Enum.reverse(post_order), &IO.inspect/1)
  end
end

Main.main()
"#;
    Drive::source("postwalk_guard_retirement.fz", source)
        .program_entry()
        .dump_stage(DumpStage::Backend);
}

#[test]
fn compiler2_semantic_analysis_does_not_reach_continuation_after_never_return() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&tel);
    let callsites = CallsiteCapture::new();
    callsites.install(&tel);

    let mut world = World::new();
    world.submit_code(
        Some("never_continuation.fz".to_string()),
        r#"
def main() do
  panic("stop")
  |> dbg()
end
"#
        .to_string(),
    );
    let root_id = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root_id,
        "a never-returning call should not keep its pipe continuation semantically live",
    );

    let main = function_id(&functions, "main", 0);
    let panic = function_id(&functions, "panic", 1);
    let dbg = function_id(&functions, "dbg", 1);
    let main_calls = callsites
        .all()
        .into_iter()
        .filter(|record| record.key.activation.root == root_id && record.key.activation.function == main)
        .collect::<Vec<_>>();

    assert!(
        main_calls
            .iter()
            .any(|record| summary_has_function(&record.summary, panic)),
        "main/0 should still publish the never-returning panic/1 edge",
    );
    assert!(
        main_calls
            .iter()
            .all(|record| !summary_has_function(&record.summary, dbg)),
        "main/0 should not publish a dbg/1 edge for a continuation that cannot receive a value",
    );
}
/// The callsite observes a zero-argument closure with an int capture on one
/// path and a binary capture on another. Its activation evidence includes the
/// capture slot even though its declared call surface has no arguments.
/// Coalescing preserves that evidence through backend settlement and retains
/// both captured return types.
#[test]
fn compiler2_coalesced_closure_target_keeps_its_capture_slot() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("coalesced_closure_capture.fz".to_string()),
        r#"
def main() do
  cap = if true, do: 1, else: "s"
  f = fn () -> cap end
  f.()
end
"#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root,
        "a closure capturing a branch-joined value must settle without truncating its activation",
    );

    let main_function = world.root_function(root);
    let main_activation = super::identity::ActivationKey::from_inputs(root, main_function, &[], world.types_mut());
    let main_return = world
        .activation_return(&main_activation)
        .and_then(PathResult::value_so_far)
        .expect("main/0 should have a settled return type before backend packaging");
    let displayed = world.types().display(&main_return);
    assert!(
        displayed.contains("int") && displayed.contains("binary"),
        "main/0 should return the captured branch-joined union of int and string, got `{displayed}`",
    );
}

#[test]
fn compiler2_semantic_callsite_preserves_distinct_function_specializations() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let functions = FunctionCapture::new();
    functions.install(&tel);
    let callsites = CallsiteCapture::new();
    callsites.install(&tel);

    let mut world = World::new();
    world.submit_code(
        Some("opaque_fn_value_join.fz".to_string()),
        include_str!("../../fixtures/00281_opaque_reducer_closure.fz").to_string(),
    );
    let root_id = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root_id,
        "reducer function refs should retain every grounded semantic specialization before artifact",
    );

    let main = function_id(&functions, "main", 0);
    let specialized = callsites
        .all()
        .into_iter()
        .filter(|record| record.key.activation.function == main)
        .find(|record| {
            let activations = record
                .summary
                .targets
                .iter()
                .filter_map(|target| target.activation.clone())
                .collect::<HashSet<_>>();
            activations.len() >= 2
        });
    assert!(
        specialized.is_some(),
        "semantic callsite summaries must preserve distinct grounded function activations instead of unioning their call surfaces: {specialized:#?}",
    );
}

#[test]
fn compiler2_semantic_callsite_retains_reduce_and_count_specializations() {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let callsites = CallsiteCapture::new();
    callsites.install(&tel);

    let mut world = World::new();
    world.submit_code(
        Some("enum_count_after_reduce_over_one_range.fz".to_string()),
        include_str!("../../fixtures/02063_enum_count_remains_correct_after_enum_reduce_retains_the_same_range.fz")
            .to_string(),
    );
    let root_id = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    drive_backend_product_to_settlement(
        &mut world,
        &tel,
        root_id,
        "the one range reduced and then counted must keep reduce and count ground callable activations distinct",
    );

    let retained_specializations = callsites.all().into_iter().find(|record| {
        let mut targets_by_callee = crate::fast_hash::HashMap::default();
        for target in &record.summary.targets {
            let Some(activation) = target.activation.as_ref() else {
                continue;
            };
            targets_by_callee
                .entry(target.callee.clone())
                .or_insert_with(Vec::new)
                .push(activation);
        }
        targets_by_callee.values().any(|activations| {
            activations.len() >= 2 && activations.windows(2).any(|pair| pair[0].arrow != pair[1].arrow)
        })
    });

    assert!(
        retained_specializations.is_some(),
        "the reduce-then-count program must publish separate grounded targets for one callable function instead of one unioned target: {:#?}",
        callsites.all(),
    );
}

/// On the production path, `P.each(42)` finds no `P` impl for an integer
/// receiver, so the walk reaches the callsite and names no target. The edge is
/// published as a call that only raises: no targets, and the last resort that
/// raises `Protocol.UndefinedError` for the receiver.
#[test]
fn a_reached_callsite_no_implementation_takes_publishes_a_raise_only_summary() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("protocol_no_impl.fz".to_string()),
        include_str!("../../fixtures/00424_protocol_no_impl.fz").to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    world.demand(Job::SeedRoot(root));
    let _ = super::drive::ExecutionContext::new(&mut world, &tel).drive();

    let entry_function = world.root_function(root);
    let entry = super::identity::ActivationKey::from_inputs(root, entry_function, &[], world.types_mut());
    // `CallSiteId` carries its span, so the identity comes from the body, not
    // from a raw index.
    let super::body::LoweredBody::Clauses { entries, .. } = &*world.lowered_body(entry_function);

    let callsite = entries
        .iter()
        .find_map(|lowered| match &lowered.tail {
            super::body::LoweredTail::DirectCall { callsite, .. } => Some(*callsite),
            _ => None,
        })
        .expect("main's body should carry the `P.each(42)` callsite");
    let key = super::semantic::CallSiteKey {
        activation: entry,
        callsite,
    };

    let summary = world
        .callsite_summary(&key)
        .expect("a callsite whose receiver no implementation takes resolves to a raise");
    assert!(summary.targets.is_empty(), "no implementation is called: {summary:?}");
    assert!(
        summary.last_resort.is_some(),
        "the call raises for the receiver instead: {summary:?}"
    );
}

/// The three fixtures every fz-kdt boundary measurement uses. Coalescing only
/// has something to hide where one callsite is reached down several rows, and
/// these are the corpus's dense cases.
const EDGE_COMPLETENESS_FIXTURES: [(&str, &str); 4] = [
    (
        "fixtures/01960_a_closure_call_edge_names_every_activation_its_walk_read.fz",
        include_str!("../../fixtures/01960_a_closure_call_edge_names_every_activation_its_walk_read.fz"),
    ),
    (
        "fixtures/00567_fz_f98_range_map_converges.fz",
        include_str!("../../fixtures/00567_fz_f98_range_map_converges.fz"),
    ),
    (
        "fixtures/00571_enum_predicate_search.fz",
        include_str!("../../fixtures/00571_enum_predicate_search.fz"),
    ),
    (
        "fixtures/00420_enum_take_drop_split.fz",
        include_str!("../../fixtures/00420_enum_take_drop_split.fz"),
    ),
];

/// fz-kdt.80: a published call edge names every activation its own walk took
/// return evidence from.
///
/// `AnalyzeActivation(a)` reads `ReturnType(k)` at exactly ONE site --
/// `prepare_function_call` -- so the `ReturnType` reads standing in `a`'s
/// ledger ARE the callee activations its walk read. Each of them fed the
/// walk's return join and its value types, so each is a dependency of the
/// boundary `a` publishes. An edge that names none of them is a boundary that
/// disagrees with the analysis behind it: demand derived from the edge cannot
/// reach the evidence the edge's own return type was built from.
///
/// This is a SUBSET claim, not an equality: an edge may legitimately name a
/// target whose `ReturnType` the walk never got to read (a callee discovered
/// this round). Only the other direction is a lie.
///
/// It is also fz-kdt.89's gate: an activation demanded, analysed and
/// `ReturnType`'d while reachable from no published edge is exactly a read
/// this sweep cannot match to a named target.
#[test]
fn a_published_call_edge_names_every_activation_the_walk_took_evidence_from() {
    let mut losses = Vec::new();
    for (name, text) in EDGE_COMPLETENESS_FIXTURES {
        let mut compiler = super::Compiler2::new(ConfiguredTelemetry::new());
        compiler.submit_code(super::CodeSubmission {
            name: Some(name.to_string()),
            text: text.to_string(),
        });
        let root = compiler.submit_root(super::RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: super::ExecutableNeed::Value,
        });
        compiler
            .drive_root_to_dump_stage(root, super::dump::DumpStage::Backend)
            .unwrap_or_else(|error| panic!("{name} should reach a backend program: {error}"));
        let world = compiler.world();

        let analyzed = world
            .work_graph
            .facts()
            .keys()
            .filter_map(|key| match key {
                super::drive::DependencyKey::Fact(FactKey::ActivationAnalyzed(activation)) => Some(activation.clone()),
                _ => None,
            })
            .collect::<Vec<_>>();

        let mut loss_events = 0_usize;
        let mut lost_keys = HashSet::default();
        let mut first = None;
        for activation in &analyzed {
            let job = Job::AnalyzeActivation(activation.clone());
            let (claims, reads) = world.standing_claims_and_reads(&job);
            let named = claims
                .iter()
                .filter_map(|claim| match claim {
                    FactKey::CallSiteTargets(callsite) => Some(callsite),
                    _ => None,
                })
                .filter_map(|callsite| world.callsite_targets(callsite))
                .flat_map(|targets| targets.targets.iter().filter_map(|edge| edge.activation.clone()))
                .collect::<HashSet<_>>();
            for read in &reads {
                let FactKey::ReturnType(callee) = read.fact() else {
                    continue;
                };
                if named.contains(callee) {
                    continue;
                }
                loss_events += 1;
                lost_keys.insert(callee.clone());
                first.get_or_insert_with(|| (activation.clone(), callee.clone()));
            }
        }
        losses.push((name, loss_events, lost_keys.len(), first));
    }

    let clean = losses.iter().all(|(_, events, _, _)| *events == 0);
    assert!(
        clean,
        "a callsite edge must name every activation its walk read a ReturnType from; \
         per fixture (loss events, distinct lost keys, first loss): {losses:#?}"
    );
}
