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

## Implementation plan on e98335018

1. **Establish the oracle.** Run the original and JSON's e4/e5 with Elixir and with the base compiler. The verified Elixir answers are respectively `{[1], :ok}`, `{[1], []}` and `{[1], :x}`. Add a positive control with the original clauses and entry `continue([], [:key], 7)`. Its key clause must run and return `{1, [{:key, 7}]}`. This distinguishes eliminating an impossible call from suppressing a legal one.
2. **Test the producer first.** In `src/compiler2/jobs/semantic.rs`, `list_ty` calls `cells_ty`, which uses `Types::cons` for the outer cell. The kernel's `cons` stores the head, possible elements and terminator. `cons_cell` additionally stores the actual tail. Build the source literal through the compiler path and compare it with two exact kernel cells. Ask whether the inferred stack admits the shorter `[:array]`, whether its first tail is exactly `[:ok]`, and whether its second tail is exactly `[]`. The shorter list is a particularly useful witness because it misses the two-cell pattern and reaches the fallback. Record each result; this prediction still needs a red test.
3. **Follow the same witnesses into the call.** Compare the caller's stack, the column before and after `World::forget_list_heads_the_key_forgot`, the column after `fold_clashes_against_standing_row`, and the input read by dispatch. For the ordered clauses the incoming stack minus the empty and marked-frame patterns must be empty. Check the surviving row's projections via `project_subject` in `src/compiler2/dispatch_reachability.rs`. Check the recursive arguments together: saved atom, empty stack, singleton list. A shared activation may admit the genuine key call from the positive control; attribute evidence to its originating call before declaring a failure.
4. **Choose the fix from the first failing check.** If the compiler has already lost the suffix at construction, exercise the existing exact-cell representation at that producer and replay the subsequent boundaries. If exact construction survives but normalization erases it, pin the difference between key identity and the evidence the body consumes. If dispatch gets an exact input and still reaches the fallback, isolate pattern subtraction or projection in the kernel. Investigate return folding only if the right recursive calls reach publication and the return still grows. Re-run the trace after each correction. Keep independent remaining failures on the ticket.
5. **Verify behavior and cost.** Add the reduced source as a three-mode fixture and preserve the positive control. Compare the base and candidate on e4/e5, array_frames.fz, archived 01860 and 01972. Record exit, output versus golden, reached recursive edges and return publications by activation. Use existing counters for recursive proof work where available. For any constructor change also check the interner work on a long flat literal: cells_ty currently bounds the number of list types it constructs independently of literal length. A global conversion of literals to exact spines would change that cost. Review that evidence before broadening the representation change. Run the workspace and existing precision and performance pins.

The proposed first deliverable is a failing test at the earliest divergent boundary, paired with the passing legal-key control. The ticket closes on the three-mode fixture and the two larger replays above.
