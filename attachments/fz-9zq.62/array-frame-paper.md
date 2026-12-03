# Where does the first impossible key enter the array decoder?

## Prediction, before the boundary probe

Start with the empty stack and saved accumulator :ok. Read one opening bracket. Constructing [:array, :ok | []] takes two cons operations. Reading the first cell must give :array alone. Reading the second must give :ok alone. Removing the [:array | _] alternative from this stack must leave the empty type. No recursive equation, scheduler run, or return publication is required to answer any of these questions.

The next push gives [:array, [], :array, :ok]. Popping twice must recover the original stack. Joining the one-frame and two-frame stacks admits two possibilities for the saved value, but every nonempty stack still starts with :array.

The earlier call trace observes the impossible key downstream. To distinguish the constructor, projection and recursive propagation, compare the compiler's list literal with an explicitly nested pair of kernel cons operations. Inspect the head, the saved field and the remainder after matching the array tag separately. If either one-frame construction fails, stop there before asking about recursion.

## One-frame observation

The inner constructor has already lost length. On #1296, projecting the tail of the constructed singleton permits another :ok cell. On the outer constructor, head = :array and the unmatched remainder = none, both as predicted. Its second cell reads :array | :ok. Thus subtraction on a freshly pushed frame passes its control. Types::cons summarizes a list by head, element and terminator. Its existing homogeneous-list tests require that summary. Compiler list_ty uses cells_ty for a literal, so the exact construction enters a summary constructor even for these two known cells. The held #1276 supplies cons_cell for this distinction, with list_ty selecting it for a multiple-cell explicit-tail construction. The identical projection and subtraction probe passes with that constructor.

Prediction for compiler replay: on the base, inspect whether the first read_key call is preceded by a pop that returns a spurious nonempty suffix, or whether joined input rows already admit a spurious head before that pop. On the prefix arm, predict that this concrete frame stays precise enough to avoid read_key. Check the 22-line program and the original independently.

A representation control: [:array, :ok] and [:array, :array, :ok] have different tails. Predict that the summary constructor assigns both the same ordinal and exact cells assign different ordinals. If the ordinals coincide, no later projection over that ordinal alone can recover both correct answers.

The base call trace distinguishes two losses. The pushed frame still has head :array after construction. The first value -> continue already admits :ok and [] in the stack head, and continue calls read_key before array_push calls continue. The bad pop therefore cannot explain the first key call. Prediction for the row probe: on the value activation receiving the recursive push, the explicit normalization forget_list_heads_the_key_forgot will erase the tag before the clash fold runs. Observe the same column on both sides of each operation.

## First differences

| Step | Hand answer | #1296 observation |
|---|---|---|
| Construct the saved cell | Popping [:ok] gives [] | The projected tail admits more :ok cells |
| Construct the frame | Popping [:array, :ok] gives [:ok] | The projected saved cell admits :array or :ok |
| Subtract the array arm from the fresh frame | No unmatched value | Empty, as predicted |
| Submit the pushed stack to recursive value | Every nonempty stack begins with :array | The submitted column has head :array; immediately after World::forget_list_heads_the_key_forgot its first cell may be :ok |
| Enter continue with the stored evidence | The key fallback is unreachable | The first read_key call precedes the first return from array_push to continue |

The distinct two- and three-cell frames receive the same ordinal on #1296 and different ordinals with exact cells. The compiler trace also confirms the second prediction. Neither the closure fold nor the clash fold changes the first offered column after the head policy. The type kernel has lost the saved position, and the compiler independently discards the surviving tag. Treating a specialization key as permission to flatten input evidence loses information about reachable branches.

## Experimental correction

Held #1276 implements the existing fz-naf.10.8 ticket. It distinguishes a constructed cell from a homogeneous list and lets a cycle-built prefix reach the body as input evidence. Its kernel constructor passes the one-frame probe. Its release compiler prints the expected result on the 22-line decoder. Combining its production changes with .61 preserves the tag across the recursive call; the complete miniature call trace contains zero calls to read_key. This bounds the claim to this frame and this reproducer. #1276's broader cost regressions and merge hold still apply.

The original archived 01860 needs a separate check at source-program scale. Counting only proven reachable returns on the miniature cannot establish convergence of the original.

With .61 and #1276 together, the uninstrumented release interpreter, JIT and executed AOT miniature all produced the Elixir golden. The uninstrumented interpreter on full 01860 stopped with `fz2 interp: compiler2 root 0 exceeded 15000 ms drive limit after 14053 jobs with 5 pending`. This run produced no settled answer for the full fixture.
