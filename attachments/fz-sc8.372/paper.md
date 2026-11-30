# fz-sc8.351 / fz-sc8.353: option C priced -- list(x) = mu X. [] | cons(x, X)

Nothing committed, no production change. Scratch code lived in /Users/j5n/Workspace/s351 and was reverted; its diff is in
`clash_test_scratch.diff` and `counters.diff` beside this file. Raw counter dumps: `out/*.jsonl`. Probes: `probes/`.
Tags: [M] measured (run, or read at file:line on develop 0f0f8ba32), [R] reasoned from code I read.
Binary: debug, CARGO_PROFILE_DEV_OPT_LEVEL=1, CARGO_INCREMENTAL=0.

## Hypotheses (written before any measurement)
- Hc1: C converges on today's fold for loop-built lists. Belief 25%.
- Hc2: C's interned-type count on the distiller is within 10% of today's. Belief 15%.
- Hc3: C removes more code than it adds. Belief 40%.

## 0. Verdicts in brief
- Hc1 (C converges on today's fold for loop-built lists): **partly refuted**. Simple loops converge: a tuple-cons stand-in for `[x | acc]` loops compiled and ran, and `clash_fold` closes a repeating ladder (including period 2, `[c, t | acc]`) to the right mu [M]. The reduction fz-9zq.47 already fails on today, `d47/p/r1.fz` (23 s user, 117k interned types, `return-did-not-converge`), still does not converge as tuple-cons: no result after 120 s (91 s user) [M]. So C moves list loops from "no fold needed" to "fold must fire", and the one place the fold is known to have a gap (nested recursive members) is where every list-of-list/stack/acc program lives.
- Hc2 (interned count within 10%): **refuted for the corpus, borderline for the distiller**. Measured on the distiller: 5435 interned types, 170 distinct (elem, last) list sigs, 343 types with a list axis. A mu list costs 3.3 interned types to build (10 vs 3 for three lists) and 5x on mixed operations (10 vs 2 inserted, 68 vs 0 tuple-emptiness steps for six ops) [M, micro-test]. Estimate (distinct sigs x ~2.3 extra + literal chains + cons-onto-list types): distiller +8% to +18%; 01971 +22%, 02047 +16%, 01860 +18%, 02060 +74% [R, from [M] counts]. Not within 10% except at the favourable end of the distiller range.
- Hc3 (removes more than it adds): **true on lines, not on risk**. Removes about 775 lines of list-only code, adds about 450-560 [R]; the added code is reuse of the tuple axis, the removed code is a bespoke calculus. About 1300 test lines mention lists and the ones that assert ListSig internals need rewriting.
- C is the only option that makes lists structurally the same as tuples. Of the two tickets' mechanisms it gives fz-sc8.353 a one-line arm (lift ListHead like TupleField) and fz-sc8.351 for free at the type level. But the activation key collapse still has to be taught what to keep (the precision does not reach the callee otherwise): section 6.
- **Recommendation: not C now. A depth-1, then re-decide.** Reasons in section 8.

## 1. Representation [R unless tagged]

### 1.1 Where cons sits
- A cons cell must be a constructor distinct from a 2-tuple: `{1, []}` is not `[1]`. Two ways:
  - **C-i, a kind on TupleSig.** `TupleSig { kind, elems }`, kind in {Tuple, Cons}, Cons always arity 2. `tuple_clause_empty` already makes two positives of different arity empty (`emptiness.rs:12-17`: `p.elems.len() != arity => true`); extending that test to kind gives cons-meet-tuple = empty for free. `phi_tuple` (`emptiness.rs:63-69`), `fuse_tuple_rects`, the tuple AxisView (`axis.rs:263-292`), clash `Head::Tuple(arity, tag)` (`clash.rs:96-100` area, `Head` enum at `clash.rs:67`), canon, order and children all work for it unchanged. The hazard is the ~100 `.tuples` reader sites that would see cons as a tuple: descr.rs 31, mod.rs 29, runtime_type_predicate.rs 14, addressed.rs 6, arrow_match.rs 5, clash.rs 3, canon.rs 3 [M, grep -c]. Every one needs a `kind == Tuple` filter, and forgetting one is a soundness bug, not a compile error.
  - **C-ii, a sixth axis** `Descr.cons: Vec<Conj<ConsSig2{head, tail}>>`. Cleaner readers, but the tuple axis machinery (`phi_tuple`, fusion, absorb, AxisView) must be instantiated for it: about 150-250 new lines and one new field through descr.rs's 27 + 31 sweeps.
  - I price C-i as the cheaper edit and C-ii as the safer one. Both need the clash `Head::Cons`.
- **`[]`** is the existing `empty_list` atom-like leaf (`Descr::empty_list`, `descr.rs:218`). It stays a list-axis-like value; under C it needs a home (the `lists` field shrinks to a single flag, or `[]` becomes an atom-axis singleton with a reserved name). It must still never be a tuple.
- **Improper terminators** are free: the tail slot holds any type. `[1 | 2]` is `cons(1, 2)`. The terminator filter (`Types::terminator`, `mod.rs:1905-1925`, "a non-empty list never terminates a list") is not needed as a constructor rule; it is needed only to spell `maybe_improper_list(a, t)` as `mu X. [] | (t minus cons) | cons(a, X)`.

### 1.2 Spellings
| type | C spelling |
|---|---|
| `[1, t]` | `cons(1, cons(t, []))` |
| `[x \| t]` | `cons(x, t)` (no fold) |
| `list(x)` | `mu X. [] \| cons(x, X)` |
| `nonempty_list(x)` | `cons(x, list(x))` (a non-recursive wrapper of the mu) |
| `maybe_improper_list(x, t)` | `mu X. [] \| t' \| cons(x, X)`, `t' = t minus cons(any, any)` |
| `nonempty_maybe_improper_list(x, t)` | `cons(x, maybe_improper_list(x, t))` |
| `any_list` (today's axis top) | `[] \| cons(any, any)`, no recursion needed |
| `hd`'s spec param `nonempty_maybe_improper_list(a, any)` | `cons(a, mu X. [] \| any_nonlist \| cons(a, X))` |

### 1.3 Canonical form [R, from `recursive.rs:1-60` and the measured micro-tests]
- `recursive.rs` already gives one id to one unfolding ("writing one unfolding interns to `T` itself", partition refinement). So `[] | cons(x, list(x))` interns to `list(x)` [M for the tuple analogue: `clash_test` `a_tuple_that_nests_itself...` passes and the folded mu equals the hand-built one].
- **Today's code does the opposite on purpose.** `recursive.rs:575-596` (`unfold_folded`) re-folds a list clause's terminator through binder tails so that `[] | cons(int, X)` where `X` is itself reads `[int]`: a mu list is normalised into the flat `(elem, last)` sig. C deletes that rule; lists become ordinary mu members.
- Union does not merge like today's elems: `list(int) | list(float)` is `[] | cons(int, mu_int) | cons(float, mu_float)`, not `list(int | float)` [M, micro-test output `{int, mu t. {int, t} | []} | {float, mu t. {float, t} | []} | []`]. That is the precision C buys and the clause growth it pays. A difference such as `list(int | :a) minus list(int)` has no clean spelling and leaves a negative clause (`... & not({int, ...})`) [M]: today's list calculus has the same shape of difficulty, but via `ConsCut` rectangles.
- The tuple axis's "residual" (`recursive.rs` doc, last section): rectangle fusion treats a recursive member as an opaque coordinate, so a spelling only fusion recognises can get a second id. Under C every list inherits that residual.

### 1.4 Does every existing list type have a faithful C spelling?
- Yes as a *set*: each `(empty, elem, last)` clause is `[] | cons(elem, mu...)` per 1.2, and the clause's negatives are `& not(cons(...))`. [R]
- No as a *constructor result*: today `cons(h, t)` over-approximates (folds `t`'s elems into one `elem`); C's `cons(h, t)` is a strict subset of it. Everything that was built as `list(e)` is still reachable. The precision change is deliberate. [R]
- Not faithful where the code relies on "list type = one sig with an `elem`": `list_element_type` is `cons.elem` (O(1) via `sole_list_element`, `mod.rs:4833`), and under C is the union of head slots over the unfolding of a mu (graph walk with a seen-set). 10+ call sites in `mod.rs`, 3 in `arrow_match.rs`, 1 in `dispatch_reachability.rs:560`, 1 in `axis.rs`. [M, grep]

## 2. Convergence dependence

### 2.1 Today: lists close by construction [M]
- `acc = [x | acc]`: `cons(x, list(T))` folds the tail's `elem` into one `elem` (`types/mod.rs:1865-1895`), so the type after one round is already `list(T ∪ x)`. The list axis has **no ascending chain of depth**; only `elem` ascends, as for any scalar.
- Counters (temporary, in `Types::cons`/`possibly_empty_cons`, `clash_fold`, the interner and `list_ty`; diff in `counters.diff`). `cons_tail_list` = cons calls whose tail is already list-typed; `grow` = result `elem` differs from the tail's; `same` = it does not (today's fixed point).

| run | interned types | with list axis | distinct (elem,last) sigs | cons calls | tail is list | of which grows | of which same |
|---|---|---|---|---|---|---|---|
| distiller (`tools/distill-telemetry.exs`, interp) | 5435 | 343 | 170 | 25712 | 500 | 1 | 499 |
| 01971 | 817 | 175 | 78 | 1212 | 12 | 2 | 10 |
| 02047 | 4412 | 662 | 314 | 34884 | 274 | 31 | 243 |
| 01860 (stops at the existing `OtpJSON.continue/7` non-convergence) | 8934 | 1473 | 702 | 19212 | 387 | 128 | 259 |
| 02060 | 65704 | 17249 | 21113 | 120777 | 10572 | 1148 | 9424 |
| `def main(), do: 1` | 38 | 7 | 3 | 43 | 0 | 0 | 0 |

(distiller via `cargo test --test distill_telemetry_test -- --nocapture` gave the same 5435/5503 totals across its four child compiles; the single-process figure above is `fz2 interp tools/distill-telemetry.exs tests/distill_telemetry/main_returns_one.jsonl`. Note the 01860 totals vary run to run: `ascents` 757 vs 1083 on two runs, the anomaly `d47/paper.md` already records.)

- A list is the tail of a cons in 0.8-9% of cons builds, and a **growing** list tail (the `acc = [x | acc]` ladder where `elem` also grows) in 0.004% (distiller), 0.9% (02060), 0.7% (01860). Most tail-list builds (499/500 on the distiller) are `same`: today's fixed point on the first evaluation.

### 2.2 Ascents the clash fold sees [M]
`clash_fold` is called at three sites (`semantic.rs:1482`, `world.rs:1180` evidence, `world.rs:4153` return). Counting calls that pass the early exits (a real ascent: constructors present, new not inside old):

| run | clash_fold calls | ascents | ascents where old or new carries a list | ascents where the TOP-LEVEL list axis differs | folds that fired | fired with a list |
|---|---|---|---|---|---|---|
| distiller | 156 | 148 | 73 | 75 | 0 | 0 |
| 01971 | 18 | 18 | 15 | 16 | 6 | 5 |
| 02047 | 337 | 304 | 198 | 204 | 0 | 0 |
| 01860 | 814 | 757 | 473 | 617* | 13 | 8 |
| 02060 | 2203 | 2159 | 2118 | 1711 | 167 | 167 |

(*the 617 is from a second run with 1083 ascents; run-to-run variation as above.)

- Read: roughly **half to four fifths of today's ascents change a list axis** (distiller 75/148, 02060 1711/2159, 02047 204/304). Today almost none needs the fold (distiller 0 of 75, 02047 0 of 204). Under C each of those is a rung of a nested cons and **would need the fold to fire** to close. That is the "convergence dependence": 75 of the distiller's ascents, 204 of 02047's, 1711 of 02060's go from closed-by-construction to closed-only-if-the-fold-folds.

### 2.3 Does the fold close nested cons? [M]
Scratch unit tests in `clash_test.rs` (diff saved), cons as the 2-tuple `{head, tail}`, nil as `:nil` or the real `[]`:

| ladder | result |
|---|---|
| `A_n = nil | {int, A_{n-1}}`, depth 2 -> 3 (atom nil and real `[]` both) | folds to `mu X. nil | {int, X}`, equal to the hand-built mu [M] |
| depth 1 -> 2 | folds (one rung is enough) [M] |
| head grows monotonically each round (`int | a1 .. a_n`) | folds every round to `mu t. nil | {int|a1..|a_n, t}`: head still ascends as a scalar, one fold per round [M] |
| period 2, `[int, :b | acc]` | folds to `mu t. nil | {int, mu u. nil | {:b, t}}` [M] |
| stack of accs (`stack = [acc | stack]`, `acc = [int | acc]`) | folds, nested mu `mu t. nil | {mu u. nil | {int, u}, t}` [M] |
| head alternating non-monotonically (int, :a1, int, :a3) | **not folded** at any rung [M] (artificial: real heads are monotone in a lattice ascent) |
| tree, `acc = [acc | acc]` | rung 1->2 not folded, 2->3 onward folds `mu t. nil | {t, t}` [M] |
| JSON-like value/acc ladder (`V_{n+1} = int | acc_n | {:o, acc_n}`, `acc_n = nil | {V_n, acc_{n-1}}`) | fires on some rungs, not on others (3->4 and 5->6 not folded), results are large nested mus; **the harness is loose (my `:nil` collides with the value union), so this row shows only that folds fire irregularly, not that it diverges** [M, weak] |

- Tuple-cons stand-ins in real fz (`probes/loop_cons.fz`, `two_acc_cons.fz`; the same programs with `[..|..]` as `loop_list.fz`, `two_acc_list.fz`), `fz2 interp`, instrumented:

| program | list form: interned / folds fired | tuple-cons form: interned / folds fired |
|---|---|---|
| loop build + rev + sum | 225 / 0 | 288 (+28%) / 2 |
| two accumulators and a stack | 851 / 5 | 1221 (+43%) / 15 |
| `d47/p/r1.fz` shape (JSON decoder reduction), `r1_cons.fz` | `return-did-not-converge`, 23 s user, 117408 interned, 58 folds [M] | no result in 120 s (91.7 s user) [M] |

All six smaller programs compile and run to completion on both forms. The last row is the open bug fz-9zq.47 in both forms; the cons form is slower, not better.

### 2.4 fz-9zq.47: does C lean on exactly that gap? [R/M]
- `d47/paper.md`: the failure is growth in input rows (`acc`, `stack`) whose members are recursive types that wrap *another* recursive member beside a different one; `judge` finds no common ancestor, so no cut, so ordinary growth. V2 (the candidate fix) passes a witness but leaves r1 and 01860 unchanged.
- Under today's model the nested members come only from lists of values (`list(v)` is a flat sig with a recursive `elem`). Under C **every list is itself a mu member**, so every list-of-list, list-in-map, stack-of-accs is a "recursive member nested in a recursive member". The class of programs that hit the gap goes from "JSON-shaped data" to "any program with two list accumulators". I measured that the stand-in is slower on r1 and still fails; I did not measure that it fails *earlier or more often* on other programs. [R]
- So: **yes, C leans on exactly that gap, and widens it.** fz-9zq.47 would become a prerequisite of C, not an independent bug.

## 3. Literal sizes [M for sizes, R for the cost model]
- Source scan (`litscan.py`, crude bracket scanner: counts top-level commas of every `[...]`, patterns included):
  - lib/ (1561 bracketed forms): largest 87 (`lib/runtime.fz:11`, an `import Kernel, only: [...]` list), then 28 (`macro.fz:450`), 14 (`macro.fz:316`), 6; 1472 have <= 1 item, 72 have 2, 14 have 3-9, 3 have 10-99. None over 100.
  - fixtures/ (4703): largest 87 (`01836`), 74 (`02071`), 73, 64; 93 in 10-99; none over 100.
  - 01860's own source: **202** at line 2035, then 55, 52, 29 [M]. During its analysis `list_ty` saw a literal of 154 items (max) and 3 literals of 100+ [M, counter `list_ty_max_items`], 19 of 10-99.
- Interned types for a literal of n items: today 1 (no tail) or 2 (`cons(first, cons(rest-union, tail))`, `list_ty` at `semantic.rs:3809-3823`). C interns one per suffix: **n** (measured n=5, 10: 5 and 10 inserted [M]). The corpus sum on the distiller: 790 literal analyses with 856 items total, so about 66 extra (+1.2%) there. For 01860's 202-item literal it is 202 instead of 2.
- GH #296 context (memory `project_fz_tuple_literal_issues`): a 308-element tuple literal already fails (`transport_shape` never settles). A 300-item list literal would be a depth-300 chain of cons types under C. I did not run that; the 202-item literal in 01860 is the nearest real case.

### 3.1 Union of a literal chain with its list type, through the existing tuple machinery [M]
`t.union(chain, mu_list)` where `chain` is an n-item literal as nested 2-tuples (heads `int`, with `:a` at i = 0, 7, 14; the n = 5, 10, 20 rows) and `mu_list = mu X. [] | {int | :a, X}`; the chain is a subtype of the mu and the union equals the mu (`union==mu true`), but the work to find that out is exponential in the literal's length:

| n | types interned by the union | tuple-emptiness steps |
|---|---|---|
| 5 | 32 | 426 |
| 10 | 1024 | 15028 |
| 20 | 1,048,576 | 15,466,360 |

(`out/chain.txt`; the same operation on the plain list model is one clause comparison.) The chain build itself is linear (n types). The explosion is the tuple axis carving a union of rectangles (`fuse_tuple_rects`, `axis.rs:840-940`), which C reuses for every list. `out/chain2.txt` separates the two cases: when the chain's heads equal the mu's head (all `int`, mu of `int`) the union is linear (n = 5, 10, 14, 20 insert 6, 11, 15, 21 types and take 0 emptiness steps); when the chain's heads are a strict subtype of the mu's (chain `int` with `:a` at position 0 only, mu of `int | :a`) it is 2^n already at n = 5 (32), 8 (256), 10 (1024). So the explosion is any literal whose heads are narrower than the list it is joined with, not just heterogeneous literals.
- Why this matters beyond literals: a branch that joins `[a, b, c]` with an accumulator typed `list(T)`, or an ascent `acc ∪ [x | acc]` with a literal start, is exactly this union. Today those are `O(1)` clause merges. Under C they need either a subtype-first shortcut in `union` that C-i/C-ii does not have today, or a bound on cons depth (the demand-truncated keys of section 6 would apply the bound to keys but not to ordinary locals).


## 4. Fold readiness (the question as asked) [M]
- Test (`clash_test.rs`, scratch, reverted): `cons(int, cons(int, []))` against `cons(int, cons(int, cons(int, [])))`, each `nil | {int, previous}` with the real `[]` as nil, via `Types::clash_fold(old, new)`.
- **Yes**: it folds, and the result equals the hand-built `t.recursive(1, |me| nil | {int, me})` (`equals_mu=true`), for both the atom nil and the real `[]` leaf. Depth 1 -> 2 also folds.
- Where it does not: the non-monotone alternating head (artificial), the tree rung 1 -> 2 (folds from 2 -> 3), and anything inside the d47 gap (2.4).
- Cost of that fold is not in the test; the unfolded literal ladders it replaces are the interning growth in section 3.

## 5. Removal ledger (lines counted with `sed -n a,bp | wc -l` on the unmodified develop files) [M for counts, R for the plan]

### Goes away
| code | where (develop) | lines |
|---|---|---|
| `ListSig`, `ConsSig`, `impl ListSig`, `MergeSig for ListSig` | `types/sigs.rs:17-66`, `330-350` | 71 |
| `ListDenotation`, `NonEmptyLists`, `ConsCut`, `positive_fragment`, `surviving_terminators`, `list_denotation`, `list_clause_empty` | `types/emptiness.rs:142-285` | 144 |
| the `LISTS` AxisView, `ends_anywhere`, `list_clause_of`, `merge_empty_list_clause` (the list axis rules) | `types/axis.rs:293-455` | 163 |
| list canonical rendering and terminator suffix | `types/canon.rs:266-313` | 48 |
| list render and compare | `types/format.rs:140-148`, `types/order.rs:251-259` | 18 |
| list constructors, `as_pure_list`, `is_pure_list_family`, the `lists` field and ~27 other `.lists` reads | `types/descr.rs:197-220, 376-402` | 51 (+27 sites edited) |
| `debug_assert_lists_merged`, `normalize_list_clauses`, `list_normal_form`, `terminator_names_committing`, `terminator_carries_lists`, `fold_terminators` | `types/mod.rs:668-681, 1047-1186` | 154 |
| `fold_tail`, `fold_tail_read_by`, `any_terminator`, `terminator` (most of it) | `types/mod.rs:1858-1925` | ~85 |
| `unfold_folded` and its binder-tail reading | `types/recursive.rs:575-600` | 26 |
| **total removed** | | **about 760-775** |

### Rewritten, not removed (no net saving; each needs the cons/mu reading)
| code | where | lines |
|---|---|---|
| `Types::list/non_empty_list/cons/possibly_empty_cons/any_list` (become mu constructors) | `types/mod.rs:1799-1856` | ~45 |
| `list_element_type`, `list_terminator_type`, `list_tail_type`, `sole_list_element`, `list_cons_coordinate` (become cycle-safe reads over a mu) | `types/mod.rs:2227-2290, 4833-4900` | ~68 |
| `convergence_collapse_list_shape`, `list_class` (keys) | `types/mod.rs:3057-3110` | 54 |
| runtime type predicate list shapes | `types/mod.rs:3651-3700, 5251-5276, 5697-5724`, `runtime_type_predicate.rs` 10 `.lists` sites | ~104 + 10 |
| `collect_list_match` | `types/arrow_match.rs:738-762` | 25 |
| `address_remap_lists` | `types/addressed.rs:477-498` | 22 |
| `ProjectionKind::ListHead/ListTail` readers | `dispatch_reachability.rs:560-561` | 2 |
| tests that assert `ListSig`/`ConsSig` internals; lines mentioning list/cons in the type tests: types_test 493, settle_questions_test 404, arrow_match_test 238, recursive_test 73, clash_test 66, emptiness_test 32 | `types/*_test.rs` | ~1300 mention lists; the subset that names the sig must be rewritten |

### Must be added [R estimates]
| addition | lines |
|---|---|
| `kind` on `TupleSig` + the arity-or-kind emptiness test (C-i), or a sixth axis (C-ii) | 40 (C-i) / 150-250 (C-ii) |
| `Head::Cons` in `clash.rs` (replaces `Head::List`) | ~5 net 0 |
| list pretty-printer: recognise `mu X. [] | cons(h, X)` and print `[h]`, `[h | t]`, so that diagnostics (9 of 49 diagnostics fixtures print a list type) read as today | ~40 |
| mu list constructors + `maybe_improper_list` terminator filter | ~40 |
| cycle-walking element reader (replaces the O(1) `sole_list_element`), plus its memo | ~40 |
| key collapse that keeps demanded cons depth and widens the rest | ~60 |
| runtime-predicate recogniser for list-shaped mu (the one-cell test needs `elem`) | ~60 |
| `kind == Tuple` filters at the ~100 `.tuples` reader sites (C-i only) | ~100 |
| a bound or demand cut on literal chains if GH #296-style literals matter | ? |
| **total added** | **about 450-560 (C-i) / 560-770 (C-ii)** |

**Hc3 verdict: true on raw lines (-775 vs +450..+560, net about -200 to -325), by a small margin that disappears under C-ii.** The nature of the exchange matters more: what leaves is a bespoke list calculus that is exact today; what arrives is reuse of the tuple machinery, applied to a type that is now recursive.

## 6. Precision [R unless tagged]
Assumes C types for literals and the pattern/guard reads; keys discussed after the table.

| probe | C's type for the thing read | result vs today |
|---|---|---|
| `a_guard_whole` `def f([c \| _] = l) when is_integer(c), do: l` | whole narrowed by `cons(int, any)` via a `ListHead` arm in `lift_projection_constraint` (`dispatch_reachability.rs:616-647`, today `_ => return None`), exactly the `TupleField` arm's code with `cons(constraint, any)`. `source ∩ cons(int, any)` = `cons(int, mu)`, no new mu needed. Second clause sees `[] | cons(bin, mu)`. | **int, passes**: same as A. Fixes 353 with a 6-line arm, but only because the tuple lift exists. |
| `b_positional` `[1, t \| []]` | `cons(1, cons(binary, []))`; `hd` reads the head slot | passes **if the activation key keeps the head** (see below) |
| `c_two_cons` `[1 \| [t]]` | same type as b (one spelling for two programs) | passes under the same condition; today both refused |
| `d_head_only` `[1 \| t]` | `cons(1, binary)` | passes (as today) |
| `e_pattern_head` `[h \| _] = [1, arg()]` | `project_subject(ListHead)` reads the head slot of the literal: `int` | **passes without keys**: a pattern in the same function never crosses an activation boundary. Today refused; A also fixes it. |
| `f_second_cell` `[_, s] = [1, arg()]` | tail slot, then head slot: `s :: binary` | still refused, with the *exact* `binary` instead of `int | binary | :nil`: the program really is wrong (`Integer.to_string(binary)`), so the refusal is correct and better worded. A and today refuse with the merged type. |
| `g_tl_hd` `hd(tl([arg(), 1]))` | `tl` returns the exact tail `cons(int, [])`; `hd` of it is `int` | passes **only if `tl`'s activation key keeps its argument's tail**: `tl` does not inspect the tail, so a demand-based key widens it. The key rule "demanded depth only" would refuse; a rule that follows return-flow would pass. Unproven. |
| `h_literal_ints` | `cons(1, cons(2, cons(3, [])))` | passes (as today) |
| `i_cons_onto_list` `[1 \| [t, 2]]` | `cons(1, cons(binary, cons(int, [])))` | passes if the key keeps the head |
| `j_hd_empty` `hd([])` | param `cons(a, any_tail)`; `[]` is outside it, so the call is the compile-time `spec/violation`, as today. A runtime `[]` arriving as `any` is still stopped by `fz_list_is_cons` (a list-cell test, representation unchanged: one reference word, `types/mod.rs:1458-1472`) | **same** |
| `k_nil_head` `hd([1, nil])` | `a` of the spec is the merged `int | :nil` (spec says `a` bounds every cell), but the body's observed head is `int`, and `refine_observed_return` meets them (`semantic.rs:3470-3495`) | passes under the same key condition |

**The key condition is the whole story for 351.** The callee body sees the activation key, and `convergence_collapse_list_shape` (`types/mod.rs:3057-3103`, `list_class` 3095-3103) rebuilds `list(elem)` from `list_element_type`. With C types fed straight into today's collapse, `elem` is the union of head slots over the unfolding, and every cell is merged again: **C by itself gives exactly today's precision for `hd([1, t])`** (b, c, i, k remain refused). What C gives is a type that *can* say it; the key must be taught to keep the demanded prefix. `keying.rs:868-876` already distinguishes `DemandPathStep::ListHead` from `ListTail`, so the demand model has the vocabulary. Under C the key class is "cons chain truncated at the demanded depth, remainder widened to `list(elem)`", the same shape as A's `head` slot, extended to depth. [R]

## 7. Side by side: A (depth 1) vs C
| axis | Option A (head slot, `ConsSig { head, elem, last }`) | Option C (cons + mu) |
|---|---|---|
| sites touched | 19 listed in `s351/paper.md` section 3 (items 1-19), almost all additive; every existing reader stays sound | ~50 sites: the 273-line list calculus is replaced, ~100 tuple-reader sites filtered (C-i) or a sixth axis threaded (C-ii), 10+ `list_element_type` callers move to a cycle walk |
| code removed | about 0 (the "homogeneous" comments and the `_ => return None`) | about 775 lines |
| code added | roughly 150-250 (head through the calculus, one axis merge rule, `list_head_type`, `ListHead` arm, key head) | about 450-560 (C-i) / 560-770 (C-ii) |
| exactness of emptiness for list difference | needs a new rectangle-union argument for head cuts (A item 9) | free: it is the existing tuple rectangle emptiness (`phi_tuple`) |
| convergence risk | none added: `elem` chain bit-identical, `head` replaces rather than ascends (A 2.2) | **high**: 50-80% of ascents change a list axis and all would need a fold; leans on fz-9zq.47's gap and widens it; r1 shape slower still |
| interning cost | `head == elem` is spelled as today, so existing ids are unchanged (testable: canon strings byte-identical); a head-differing list adds one clause | distinct sigs x ~3.3 per mu, plus unions/differences of mus 5x (10 vs 2 inserted, 68 vs 0 emptiness steps); +8..18% (distiller) to +74% (02060) estimated; literal of n items = n types (+O(2^n) union cost: section 3 chain results) |
| key cardinality | collapse keeps `head` where demanded, else widens to `elem`; at most one extra activation per distinct head type | collapse must truncate cons depth by demand; a distinct key per demanded prefix shape; unbounded depth if recursive demands are not cut |
| precision gained | head only: a, b, c, d, e, i, k; not f, g | whole depth, no cap: a-e, h, i, k and the type of `tl`; f gives the exact (correct) refusal; g only if keys follow return-flow |
| other effects | none | `list(a) | list(b)` stops merging into `list(a|b)` (clause growth, more precise); diagnostic rendering needs a list recogniser; the `unfold_folded` list rule is deleted |
| ticket coverage | closes 351 and 353 (353 through the new `ListHead` arm) | closes 353 the same way (a 6-line arm), 351 only after the key work |

## 8. Recommendation
- **Do not take C under 351/353.** Keep **A (depth 1)**: a `head` slot that is spelled as `elem` when homogeneous, so every existing id is unchanged, no ascending chain is introduced, and the two tickets close with the same primitive.
- Why, with the numbers:
  1. **Convergence**: C turns 75 of the distiller's 148 ascents (204 of 304 in 02047, 1711 of 2159 in 02060) from closed-by-construction into closed-only-if-the-fold-folds. The fold does close the simple ladders (4) and fails or is slower exactly where fz-9zq.47 already fails: the r1 reduction does not finish as tuple-cons in 120 s. fz-9zq.47 becomes C's prerequisite.
  2. **Cost**: a mu list is 3.3x the interns of a flat list to build and 5x on binary operations; the distiller is +8..18% and 02060 +74% by estimate; and a literal chain unioned with its list type is exponential in the literal's length through the reused tuple carving (1,048,576 types at n = 20 [M]). The corpus has a 202-item literal in 01860.
  3. **Precision**: C's win over A (depth beyond the head) matters for f and g only, and g needs a key rule C does not supply. The lib sites section 4 of `s351/paper.md` found need the head only.
  4. **Keys**: C alone gives today's precision for `hd([1, t])` because the key collapse rebuilds `list(elem)`. The key work C needs is the key work A needs.
  5. **Removal**: C deletes ~775 lines of list-only calculus; that is its real attraction and it is genuine. It also adds 450-770 and rewrites another ~300, and swaps an exact bespoke calculus for the tuple one on a recursive type.
- What I would keep from C: (a) the 6-line `ListHead`/`ListTail` arms in `lift_projection_constraint` are independent of the sig shape and are 353's fix under any option; (b) list differences are exact tuple-rectangle questions under C and need a new rectangle argument under A (item 9 there): if A's item 9 proves costly, that is the point at which to revisit C; (c) `Head::Cons` in the clash walk is the same slot vector as A's `[head, elem, last]` and so extends to C unchanged.
- Gate for revisiting C: fz-9zq.47 fixed (r1 and 01860 converge), the literal-chain union shortcut in place (union of a subtype chain is O(depth)), and the distiller's interned count measured on a real prototype, not an estimate.

## 9. Open items and caveats
- Hc2's figures for the corpus are estimates built from measured counts (distinct sigs, literal sizes) and a measured per-mu cost; I did not implement C. The tuple-cons stand-ins (real compiler, tuples for cons) give +28% and +43% interned on two small programs.
- The JSON-ladder row in 2.3 is weak (my stand-in `:nil` collides with the value union). Treat it as "folds fire irregularly", not as divergence.
- 01860 stops at its existing `OtpJSON.continue/7` non-convergence in 1.5 s, so its counters cover the part of the compile before that.
- The machine was under load (load average 68-77) for most of the session, so no timings are quoted except as order of magnitude.
- Probe g's verdict under C depends on how the key follows a returned tail; I did not test it.
