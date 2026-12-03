# The marked frame in continue/3

For the closed entry call, there are exactly two reachable calls.

| Call | acc | stack | value | First matching clause |
| --- | --- | --- | --- | --- |
| Entry | [] | [:array, :ok] | 1 | Pop both frame cells |
| After the pop | :ok | [] | [1] | Return {[1], :ok} |

Every successful path returns through the empty-stack clause. No invocation enters the key clause. The two calls can share a return answer. This trace specifies concrete reachability, not how many jobs the compiler must schedule. When integers are abstracted to int, check the constructor and the saved atom independently of literal precision.

## First experiment

Trace the source stack at construction, at the callee entry and after the ordered pattern tests. Then trace the three arguments passed to each recursive call and the first published return. At each boundary check whether the represented alternatives still exclude entry into the key clause and whether the pop restores exactly :ok and an empty stack. If the input and pop pass, inspect return propagation. A growing return or a large rendered event alone cannot identify which boundary lost the information.

Use JSON's e4 (empty saved value) and e5 (distinct saved atom) as a passing and failing control. Check Elixir for each control’s own result. Compare compact type identities and membership questions before rendering large types. Pin the earliest violated contract with a failing test before changing its owner.

## Completion

The source becomes a fixture matching Elixir in the interpreter, JIT and executed AOT. Use develop e98335018, the merge of #1318, as the baseline for both replays. JSON reproduced .64 on this exact commit. Compare array_frames.fz and archived 01860 there and with only the .64 change, using the existing limits. Record outcomes separately. Use the first divergence in each program to decide whether .64 actually blocks .62.
