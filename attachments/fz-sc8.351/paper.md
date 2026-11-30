# fz-sc8.351 / fz-sc8.353: one list shape that keeps the head

Research paper. No production code was written and nothing was committed.
Worktree: `/Users/j5n/Workspace/s351` (detached at origin/develop `0f0f8ba32`).
Binary: `target/debug/fz2`, built once at `CARGO_PROFILE_DEV_OPT_LEVEL=1 CARGO_INCREMENTAL=0`.
Extra probes written for this paper: `/Users/j5n/Workspace/fz-probes/s351/probes/`.

Tags: **[M]** = measured by running fz2 or reading the file at the cited line. **[R]** = reasoned from code I read, not run.
Paths are relative to `src/compiler2/` unless they start with `lib/`, `src/`, `.agent/` or `fixtures/`.

## 0. Answer in brief

- Today a non-empty list type is `ConsSig { elem, last }`. `elem` bounds EVERY cell and there is no slot for the first cell alone. [M] (`types/sigs.rs:36-39`)
- `[1, t]` loses its head in two places, and both are the same fold. The literal builder unions its items (`jobs/semantic.rs:3809-3823`). `Types::cons` then folds the tail's elements into `elem` (`types/mod.rs:1824-1830`, `fold_tail` at `1865-1895`). [M]
- `[1 | t]` works only because `t` is not a list, so the fold adds nothing. [M]
- fz-sc8.353 needs the same missing slot from the other side. A guard on the head of a pattern cannot narrow the whole, because `lift_projection_constraint` has no list arm (`dispatch_reachability.rs:616-647`, `_ => return None`) and no list type can say "head is int". [M]/[R]
- **Recommendation: Option A with depth bound 1.** A non-empty list sig gains `head: Ty`, with the invariant `head ⊆ elem`. `head == elem` is today's homogeneous list, so every existing type is unchanged.
  - `elem` keeps meaning "every cell", so every existing reader stays sound with no edit.
  - Only head readers and head writers change.
  - The same primitive serves both tickets: `cons(head, tail)` builds it and `lift_projection_constraint(ListHead)` narrows with it.
- A positional prefix (B) and nested cons (A, depth > 1) fix `hd(tl(..))` and second-cell reads. I found no lib/ caller that needs them. They are noted as an extension, not proposed, and any decision to omit them needs the user's authorization (see section 3).

## 1. How Types represents lists today

### 1.1 Data model [M]

- `Descr.lists: Vec<Conj<ListSig>>` (`types/descr.rs:59`). It is a DNF clause list: positives and negatives of `ListSig`.
- `ListSig { empty: bool, cons: Option<ConsSig> }` (`types/sigs.rs:20-23`).
- `ConsSig { elem, last }` (`types/sigs.rs:36-39`) denotes every non-empty list whose cells all lie in `elem` and whose terminator lies in `last`. A proper list has `last = []`.
- A clause denotes "holds `[]`?" plus "which non-empty lists" (`types/emptiness.rs:142-162`). The denotation is the single reader of a clause: emptiness, normal form and canon all use it.
- This is Elixir's `list_descr`: homogeneous, with a terminator. `.agent/docs/set-theoretic-types.md:170-176` says the same.

### 1.2 Builders [M]

- `Types::cons(head, tail)` (`types/mod.rs:1824-1830`) calls `fold_tail(head, tail)`. The doc comment says it is "Elixir's `non_empty_list(head, tail)`, and every list type with a terminator is built through it".
- `fold_tail_read_by` (`types/mod.rs:1865-1895`) pushes `head` into `elems`. For each list in the tail it pushes that list's `elem` into `elems`, and the tail's own non-list part and terminator into `ends`. It then joins `elems` by union into ONE `elem`. This is the exact line where a head becomes indistinguishable from later cells.
- `list_ty` (`jobs/semantic.rs:3809-3823`): `[a, b | t]` is `cons(a ∪ b, t)`. The docstring says so.
- Other builders: `terminated_list` for spec syntax (`resolve.rs:170-192`), `possibly_empty_cons` (`types/mod.rs:1836`), and `list` / `non_empty_list` (`types/mod.rs:1804-1816`). All route through `Descr::list_of` / `non_empty_list_of`.

### 1.3 Why d_head_only keeps the head and the others do not [M]

I ran the probes on release-equivalent dev opt-level 1, with develop's strict extern rule. Each is `Integer.to_string(hd(f(arg())))`.

| probe | list | result |
|---|---|---|
| d_head_only | `[1 \| t]`, t binary | prints `1` |
| b_positional | `[1, t \| []]` | refused, `(int \| binary \| :nil)` |
| c_two_cons | `[1 \| [t]]` | refused, `(int \| binary \| :nil)` |
| a_guard_whole | `def f([c \| _] = l) when is_integer(c), do: l` | refused, `(int \| binary)` |
| mue9/cp_head_is_int | `[cp \| _] = :unicode_util.cp(rest)` | refused, `(int \| binary)` |

- Case `[1 | t]`: `t` has no list axis, so `fold_tail` pushes `t` to `ends` and `elem = int`. The head is intact only because the tail contributes no elements. [R, from 1865-1895; d_head_only [M]]
- Case `[1 | [t]]`: the tail is `list(binary)`, so `elems = {int, binary}`. The head is lost in the builder (`fold_tail`), not in normalisation, union or interning. [R]
- Normalisation (`list_normal_form`, `types/mod.rs:1058-1096`) only rewrites a clause to what its denotation says. It never invents or removes a head distinction, because the denotation has none. [R]
- The `:nil` in b and c is not hd's. It is `Enum.at`'s `a | nil`. fz-sc8.352 already established this and I did not re-derive it. [M for the probe text]

### 1.4 Extra probes (this paper) [M]

All run on the same binary.

| probe | what it shows | result |
|---|---|---|
| h_literal_ints `hd([1,2,3])` | homogeneous works | prints `1` |
| e_pattern_head `[h \| _] = [1, arg()]` | pattern projection of the head | refused `(int \| binary \| :nil)` |
| f_second_cell `[_, s] = [1, arg()]` | second cell | refused (merged) |
| g_tl_hd `hd(tl([arg(), 1]))` | positional through tl | refused (merged) |
| i_cons_onto_list `[1 \| [t, 2]]` | head over a list tail | refused (merged) |
| k_nil_head `hd([1, nil])` | fz-sc8.352's `int \| :nil` case | refused `(int \| :nil)` |
| j_hd_empty `hd([])` | Elixir parity | compile-time `spec/violation`, `([])` not in hd's domain |

So `e` (a pattern read of the head of a literal list) also fails today. It is fixed by the same head slot. `f` and `g` need the second cell, which is out of scope for A1.

### 1.5 How hd, tl and patterns read a list [M]

- `hd` is `@spec hd(nonempty_maybe_improper_list(a, any)) :: a` with body `head_of(list)`, and `head_of([head | _])` is a pattern projection (`lib/kernel.fz:1242-1243, 1265-1266`).
- A pattern head reads `ProjectionKind::ListHead => types.list_element_type(&source)`, and a tail reads `list_tail_type` (`dispatch_reachability.rs:560-561`).
- `list_element_type` returns `cons.elem` joined over clauses (`types/mod.rs:2227-2238`, free fn `4865-4868` via `list_cons_coordinate`). `list_tail_type` is `cons(elem, last) ∪ last` (`types/mod.rs:2256-2264`).
- So today the head of ANY list is `elem`. A head slot makes `ListHead` the only reader that must change.

### 1.6 Where the call's result comes from (this decides what must change) [M]/[R]

- For a non-extern, `return_evidence = refine_observed_return(observed, contract)`: the body's observed result met with the spec result (`jobs/semantic.rs:3470-3495`, call at `592-604`).
- The spec result `a` is instantiated by the witness's `list_element_type` (`types/arrow_match.rs:748-760`, `collect_list_match`). That is the merged element, and that is the only sound reading of `nonempty_maybe_improper_list(a, any) :: a`, which says `a` bounds every cell. [R]
- So `hd([1, t])` comes out `int` only if the BODY's observed return is `int`, because `observed ∩ (int|binary)` is then `int`. The spec need not change. [R]
- The body's observed return is computed in `hd`'s activation, which is keyed by a collapsed list class. See 2.4. The key must keep the head, or the body sees the merged element. [R]

## 2. Recursive types, the clash fold and the keys

### 2.1 Clash fold [M]

- The Van Hentenryck-style walk records for each list `Head::List` with child slots `[elem, last]` (`types/clash.rs:96-100`) and rewrites them at `510-515`.
- Lists have no special treatment beyond those two slots. Growth through `elem`/`last` folds like a tuple slot.
- `recursive.rs:579-596` (`unfold_folded`) re-folds a plain sig's terminator through binder tails with the same `fold_tail_read_by` that `cons` uses. It writes `ConsSig { elem, last }` back.

### 2.2 What a head slot means for the fold [R]

- A head slot is a third child of the list node: `[head, elem, last]`.
- To keep slot positions aligned between a previous iterate and a new one, `head` is a plain `Ty` (not an `Option`). A merged list has `head == elem`, so both slots point at the same handle. A back-edge at the head slot is then the same back-edge as at `elem`. A fold that fires at `elem` and at `head` with one child handle needs a check that `apply_plan` handles two cuts to one child; that is a unit test to write, not a design change.
- Convergence: today's `elem` after one more `[x | acc]` is `elem ∪ x`. With a head slot, the new head is `x` only (it REPLACES, it does not grow), and the new `elem` is `old head ∪ old elem ∪ ...` which equals today's `elem`. So the elem chain is bit-identical to today's and the head chain is not an ascending chain at all. Convergence is no worse. [R]
- `fold_tail` on the tail: `elem(new) = head ∪ tail.elem`; `head(new) = head`. `fold_terminators` (`types/mod.rs:1164-1175`) re-folds terminators carrying lists the same way and must carry the head through.

### 2.3 Interning cost [R]

- One extra `Ty` per sig in the hash, equality and order (`types/order.rs:251-260`, `canon.rs`). A merged list (`head == elem`) is spelled exactly as before, so ids of existing types are unchanged if the canonical form keeps `head == elem` for every homogeneous list. This is a testable invariant: canon strings of every existing type are byte-identical.
- Clause counts can grow only where heads differ and `elem`/`last` also differ. When `elem` and `last` are equal, two clauses `{h1,e,l} ∪ {h2,e,l}` are exactly `{h1∪h2, e, l}`, so the axis should merge them. Today two lists with equal `elem`/`last` were already one clause, so head must not split what elem merged. This merge is a new axis rule and is the main canonicity risk (section 3.A).
- A case that gets worse: `{h:1, e:{1,2}}` against `{h:2, e:{1,2,3}}`. Today the first is covered by the second (merged, one clause). With heads, `1 ⊄ 2`, so there are two clauses. Counting these is H4 in section 6.

### 2.4 Keys collapse a list to `list(elem)` and would drop the head [M]

- `convergence_collapse_list_shape` (`types/mod.rs:3057-3086`) takes `list_element_type` as the element, collapses it by demand, then `list_class(elem, &ty)` (`3095-3103`) rebuilds `list(elem)`. `convergence_class` (`2540-2575`) does the same for unaddressed classes.
- Demand reaches a list only as `DispatchDemand::ListShape(elem_demand)` (`types/mod.rs:2906, 4816`), and the key step is `AddrStep::Elem` (`types/addressed.rs:487-493`). `keying.rs:868-876` already distinguishes `DemandPathStep::ListHead` from `ListTail` when it builds a list, so the demand model has a head step. The addressed key model does not.
- So any callee reading only the head would be keyed on a head-less class, and `hd([1, t])`'s body would see the merged element. [R]
- This is the largest hidden cost of the recommendation: key collapse must keep `head` where the callee demands it and widen it to `elem` where nothing reads it. Widening is sound because `head ⊆ elem`. The risk is key cardinality: a head kept in keys multiplies activations (measure in H5).

## 3. Options

### Option A (depth 1) — a head slot beside the merged cells. RECOMMENDED

**Data model.**
`ConsSig { head: Ty, elem: Ty, last: Ty }` with `head ⊆ elem`. The denotation is: non-empty lists whose first cell is in `head`, every cell in `elem`, terminator in `last`. `head == elem` is today's list.

**Constructors.**
- `ListSig::non_empty(elem, last)` and `possibly_empty` set `head = elem` (`types/sigs.rs:47-66`).
- A new `Types::cons(head, tail)`: `fold_tail` returns `(elem, last)` as today, and the sig is `{head: head ∩ elem, elem, last}`. Nothing else about the fold changes.
- A head-only constructor `Types::cons_with_head(head)` is `{head, elem: any, last: any_terminator}`. It is the pattern shape `[c | _]` and the 353 narrowing primitive.

**Sites that change** [R unless noted; line numbers are the current code]

Data model:
1. `types/sigs.rs:36-66` — `ConsSig` field and constructors.
2. `types/sigs.rs:330-350` — `intersect_pos`: `head = (a.head ∩ b.head) ∩ elem`.
3. `types/children.rs:46, 86` — child enumeration and mapping gain `head`.
4. `types/order.rs:251-260`, `types/canon.rs:266-290`, `types/format.rs:140-147` — comparison and rendering. Render the head only when `head ≠ elem`.
5. `types/addressed.rs:485-494` — one more address step for the head, or `address_child` of the head.
6. `types/clash.rs:96-100, 510-515` — slot vector `[head, elem, last]`.
7. `types/recursive.rs:579-596` — `unfold_folded` carries `head`.

Calculus (`types/emptiness.rs`, `types/axis.rs`):
8. `positive_fragment` (`emptiness.rs:194-205`) meets heads as it meets elems.
9. `surviving_terminators` (`emptiness.rs:212-225`) and `list_denotation` (`228-270`). A subtraction escapes by a cell outside its `elem`, by a head outside its `head`, or by a terminator outside its `last`. A cut that covers `elem` constrains the pair `(head, last)` and is a rectangle in that pair, so exact emptiness is the same rectangle-union question the tuple path already answers (`emptiness.rs:12-75`, `tuple_clause_empty` and `phi_tuple`). For the common negative of a head-only pattern (cut `elem = any`, `last = any`) the difference is exactly `head ∖ cut.head`. `ConsCut` and `NonEmptyLists` gain `head`.
10. `axis.rs:293-380` (`LISTS`): `clause_covers` adds `sub(a.head, b.head)`, `coverage` adds the head to its wider filter, `plain_top` is unchanged (the top has `head = any`). `list_clause_of` (`395-420`) writes `head` from the denotation. A new rule merges clauses that differ only in `head`.
11. `types/mod.rs:1058-1096, 1164-1175` — `list_normal_form` and `fold_terminators` carry `head`.
12. `types/mod.rs:1824-1840` — `cons` / `possibly_empty_cons`.
13. `list_ty` in `jobs/semantic.rs:3809-3823` keeps `head = first item`, `elem = ∪ of all items and the tail`. It builds `cons(first, cons(∪ rest, tail))`. One extra `cons`; no per-item interning for long literals.

Readers:
14. New `Types::list_head_type(a)`, a head analogue of `list_element_type` (`types/mod.rs:2227-2238`). It joins `cons.head` over clauses, with the same `list_cons_coordinate` machinery (`4865-4880`).
15. `dispatch_reachability.rs:560` — `ProjectionKind::ListHead` calls `list_head_type`.
16. `dispatch_reachability.rs:616-647` — `lift_projection_constraint` gains a `ProjectionKind::ListHead` arm: `Some(lift(source, cons_with_head(constraint)))`. That arm is fz-sc8.353's fix; for the whole to be narrowed it is met with the clause input type.
17. Keys: `types/mod.rs:3057-3103` and `convergence_class` at `2540-2575` carry or widen the head (2.4).
18. `runtime_type_predicate.rs:142-150, 685-700, 1654` and `types/mod.rs:3651-3682, 4004`. Their text says a list is "HOMOGENEOUS by construction", and that is the comment, not the logic, that stops being true. They read `elem`, which stays "every cell", so they stay sound unchanged. Using `head` for the one-head test would be a separate optimisation. It is exact on rejection and erasing on acceptance, as before. Not proposed here.
19. Docs: `.agent/docs/set-theoretic-types.md:170-176, 288`, `canonical-form.md:89`, `type-specialization.md:43-46`, `dispatch-matrix.md:712-725, 1165`, `specs.md` worked example.

**What is removed.**
- The `_ => return None` gap for lists in `lift_projection_constraint` (353).
- The "homogeneous by construction" claim in four docs and three code comments; they become "every cell lies in `elem`; the first lies in `head`".
- No type, pass or lib workaround is deleted, because I found none keyed to either ticket (grep for `sc8.351`, `sc8.353`, `list-precision` over `lib/`, `src/`, `.agent/`, `tests/` found nothing). [M]
- Candidate removals once it lands (to be proven, not assumed): the `:unicode_util` `@spec next :: maybe_improper_list | ...` is wider than it needs to be and could be tightened; the qbh refusals that fire only on `cp`'s head.

**Soundness against Elixir.** [R]
- A type is a set of runtime values. `head ∈ h` is a claim about the first cell of every value in the set. Every builder produces it from the first item's own type, so it holds for each value built. Intersection, union and difference are defined on the denotation, so they preserve it.
- Elixir's merged `non_empty_list(int | binary)` is a superset of the new `{head: int, elem: int | binary}`. fz therefore never contradicts Elixir's typing; it only claims less. Spec admission for a `[integer | binary]` parameter still accepts, and for a `[integer]` parameter still refuses (`elem` is unchanged).
- `hd([])`: the `empty` flag is separate from `cons`. The guard `fz_list_is_cons` still excludes `[]`. A literal `hd([])` is still the compile-time `spec/violation` [M, probe j]. A runtime `[]` flowing in as `any` still raises `ArgumentError`. Fixture `01104` covers hd/tl on non-lists, and the ticket asks for a three-path `hd([])` test.
- A guard `when is_integer(c)` narrows the whole by `head ∩ int`. The false branch is the difference by `{head: int, elem: any, last: any}`, and that is exact (item 9), so no clause is lost.
- Native: `Prim::ListHead` takes an int-typed fast path when the destination value is `int` (`native_codegen/prim.rs:1479-1488`). A wrong head claim would make native read the wrong representation, so every builder and narrowing must be proven, and the three-path parity test is the gate. List representation is one reference word regardless of refinement (`types/mod.rs:1458-1472`), so no layout changes. [R]

**Risks to the fold and convergence.** [R]
- A. Canonicity: `{h1,e,l} ∪ {h2,e,l}` vs `{h1∪h2,e,l}`. The axis must merge, or two ids spell one denotation. Gate: `tools/canon-gate.sh` (exists [M]) and the `canonical-form` doc.
- B. Exact emptiness for several head-covering cuts, which is a rectangle-union question. It is bounded by the number of negatives in one clause, as for tuples.
- C. Key cardinality (2.4).
- D. Coverage `Unproven` answers fall to the exact question, as terminator splits already do (`axis.rs:340-358`).

### Option B — known-length positional prefix, then a merged tail

**Data model.** `ConsSig { prefix: Vec<Ty>, elem, last }`. A list is `prefix` cells followed by any number of cells in `elem`.

**Sites.** All of A's sites, plus: length arithmetic in meet, union and difference (a prefix of length 2 against one of length 3); a prefix cap `K` with a widening rule (`acc = [x | acc]` grows the prefix by one every iteration, so without `K` there is no convergence); `list_tail_type` returns a shorter prefix, which is a new type per `tl` (`types/mod.rs:2256`); keys carry a prefix; the clash walk's slot count varies with the prefix length, so slot alignment between iterates breaks (`clash.rs:96-100`).

**Removed.** Nothing beyond A.

**Fold and convergence risk.** Highest of the three. The prefix is an ascending chain that only `K` stops, and widening at `K` is a new non-monotone step. A has no such chain.

**Gain over A.** `hd(tl(l))`, `[_, s] = l`, and the second-cell narrowing of `[cp1 | [cp2 | _] = cont]` at `lib/erlang_string.fz:136, 343`. Probes f and g are the witnesses. I found no lib/ site that is refused only because of the second cell.

**Verdict.** Not for this pair of tickets. If the user wants it, it is a strict extension of A: `head` becomes `prefix[0]`.

### Option A at depth > 1 — nested cons (`ConsSig { head, tail: Ty }`)

- This is B with the prefix spelled as nested types. It needs the same cap. Where the cap collapses, it falls back to `(elem, last)`.
- Each interned nesting level is a new descriptor, so a literal of `n` items costs `n` interns where A costs 2. The code already has a measurable motivation to avoid that: GH #296 about literals of 300+ elements (memory `project_fz_tuple_literal_issues`).
- Same risk profile as B. Not recommended.

### Option C — a cons cell as a pair under a recursive type: `list(T) = μX. [] | {T, X}`

- It would delete `ListSig`, `ConsSig`, `list_denotation`, `fold_tail`, `fold_terminators`, `terminator()`, `as_pure_list` and the list axis rules. The type system would then have no list special cases.
- But every list becomes a recursive type, and every list-building loop depends on the clash fold turning nested cons into a back-edge. Today the closed `(elem, last)` form needs none of that. Proportional compilation is the stated north star, and the cost cannot be judged without a prototype. [R]
- It is the only option that gives arbitrary position precision with no cap. Rejected for this ticket because the cost is unmeasured. A cheap experiment: count clash folds that fire on list loops in the distiller, and compare the descriptor reads.
- Option A does not preclude C. A cons sig with `head` is the first step toward the pair form.

## 4. Who benefits

All found by grep and reading in this worktree. [M]

**Head-of-the-whole narrowing (fz-sc8.353):**
- `lib/unicode_util.fz:45` `cp([c | _] = l)`, `:98` `cpl_1_cont3([c | _] = t)`, `:104` `cp_no_bin([c | _] = l)`, `:143` `gc([c] = r)`, `:152` `gc([c1 | t1] = t)`, `:185` `[c2 | _] = t3 when is_integer(c2)`.
- `lib/erlang_string.fz:136` `take_l([cp1 | [cp2 | _] = cont] = str ...)`, `:182` `take_lc([cp1 | cont] = str0 ...)`, `:240` `take_t([cp1 | cont] = str0 ...)`, `:343` `take_tc(...)`.
- Others with the same shape: `lib/macro.fz:485`, `lib/unicode.fz:69`.
- Each returns or passes the whole after guarding its head, and today the head of that whole is the merged element.

**Head over a list tail or a positional literal (fz-sc8.351):**
- `lib/unicode_util.fz:59` `cpl(<<c::utf8, t::binary>>, r)` is `[c, t | r]`. `:79` `cpl_cont3` is the same shape.
- Also every `[c | cpl_cont(t, r)]` and `[c | cpl_cont2(t, r)]` at `:50-51, 71-72` and similar. The tail is a list-valued call result, so the old `fold_tail` pulls `cpl_cont`'s `binary`-headed cells into `elem`. This is more common than the `[c, t | r]` form: grep counts `[x | call(...)]` in `enum.fz` (12), `string.fz` (4), `keyword.fz` and `kernel.fz` (3 each), `unicode_util.fz` and `erlang_string.fz` (2 each). Most of these are homogeneous and unaffected. They are an upper bound on candidates, not a list of beneficiaries.
- `cp`'s head is int exactly when all of its list-returning clauses have an int head: `l` (353), `cpl(...)` (351), `[c | r]` and the recursion. [R]

**Readers of those results in `lib/erlang_string.fz`** that destructure a head:
- `:128` (`{[cp | a], [cp | b]}` on two `cp` results), `:464-472` (`cp_prefix`, `cp_prefix_1`), `:503` (`search_cp`: `[cp | _] = :unicode_util.cp(pattern)` and then `[cp | search_cp(seps)]` against `@spec [integer]`), `:157, 185, 213, 243, 299, 394, 525, 542, 576-612` (the `gc` readers; a `gc` head is `integer | [integer]`, so these gain precision, not new admission).
- Which of these are refused today under the strict rule needs the lib sweep in H3 and I did not run it.

**Expected effect of the strict extern rule:** `Integer.to_string(hd(cp(x)))` and any extern that takes the head of `cp`'s result is the witness (`probes/mue9/cp_head_is_int.fz`).

**Possible secondary win:** `Prim::ListHead` takes the unboxed int path when the head is typed int (`native_codegen/prim.rs:1479`). That is a codegen gain only if the head slot reaches `value_types`. [R]

## 5. What this does NOT fix

- `hd(tl(l))`, `[_, s] = l`, and any second-cell read (probes f, g). Needs B.
- `tl` of a list is still `list(elem)` with no head distinction of its own (`types/mod.rs:2256-2264`). With A it could carry `head = elem`, which is today's behaviour.
- A guard on a LATER cell, like `[cp1 | [cp2 | _] = cont]`'s `cp2` narrowing the outer whole: the inner whole `cont` is narrowed, the outer second cell is not.

## 6. Measurement plan

Baselines to record BEFORE the change, at the exact base commit (a lesson from `feedback_remeasure_baseline_at_exact_commit`). The base is `0f0f8ba32`; the binary above is that commit's debug build.

**H1 — probes.**
- Belief: after A, `a_guard_whole`, `b_positional`, `c_two_cons`, `d_head_only` and `e_pattern_head` print `1` on `run`, `interp` and `build`. `mue9/cp_head_is_int.fz` types `cp`'s head `int`. `f_second_cell`, `g_tl_hd` and `i_cons_onto_list` (tail `[t, 2]`, head `1`, so this one should pass) are the discriminators: expected `i` prints `1`, `f` and `g` stay refused.
- Belief: `hd([])` is still a compile-time `spec/violation` and still raises at run time when `any` flows in, on all three paths. `k_nil_head` still refuses `(int | :nil)` (the head is `1`, so it should pass; if it does not the head slot is not reaching the builder).
- Measure: print each probe's inferred head type through the refusal text, as done in 1.3, and the three-path outputs.

**H2 — corpus.**
- `cargo test --test fixture_matrix`. Belief: every fixture's stdout is unchanged; the only expected churn is `.expected.diagnostics` files that print a list type with distinct head and elem. Of 49 diagnostics fixtures, 9 mention a list type [M]; I expect 0-3 to change text. Any change is re-blessed only after the diff shows a head distinction and nothing else.
- Lib contract pins: `cargo test --lib compiler2::contract_test` and `--lib compiler2::types`. Belief: all existing type tests pass unchanged except those that assert an `elem` for a literal like `[1, 2]`; new tests must be written first (TDD), one per site in section 3.
- Distiller: `cargo test --test distill_telemetry_test -- --nocapture`. Belief: totals unchanged to within noise on a corpus where lists are mostly homogeneous (so `head == elem` and nothing changes).
- Canon gate: `tools/canon-gate.sh`. Belief: canon strings of every existing homogeneous list are byte-identical.
- Run one heavy process at a time.

**H3 — lib precision and admission.**
- Compile `lib/unicode_util.fz` and `lib/erlang_string.fz` with `--log-telemetry` before and after. Belief: `cp`'s head becomes `int`; the head of `cpl` becomes `int`; the head of `gc` stays `integer | [integer]`; the number of strict-extern refusals attributable to a head merge goes down by the count at the cp/cpl/take_* sites in section 4. Measure by counting `spec/violation` diagnostics on a program that exercises each `:string` entry point.
- Belief: no previously accepted program becomes refused (a head is only narrower, so any `⊆` check that passed still passes).

**H4 — interning and clash cost.**
- Belief: for programs with only homogeneous lists, descriptor reads and interned-type counts are identical, since the canonical form is unchanged.
- Belief: for a list-literal-heavy program the clause count per list axis grows by at most the number of distinct (`head`, `elem`, `last`) triples. Measure with `walker_cost_test`-style descriptor-read counts (`types/walker_cost_test.rs:11-28`) on `[1, t]`, `[t, 1]`, a 300-element literal, and `acc = [x | acc]` in a loop.
- Belief: no new clash folds fire on list loops, because `elem` evolves as before and `head` is replaced. Measure fold counts from the telemetry (`take_clash_folds`).

**H5 — keys and specialization.**
- Belief: keeping `head` in a key only when the callee demands it adds no activations for lists that were already homogeneous, and adds at most one per distinct head type otherwise. Measure activation counts for the lib before and after, and for the four probes (`Kernel.hd/1` should be keyed on a head-int class, as `specs.md` says it is for `[int]`).

**H6 — precision.**
- Belief: `hd(xs)` for `xs :: [integer]` is still keyed `Kernel.hd/1([int]) => int` (fixture `02108`, `specs.md` worked example) with no change in the key text.
- Belief: a guard on the head narrows the whole in both directions: the clause that follows a failed `when is_integer(c)` sees the head without `int`. Write the probe `def f([c|_] = l) when is_integer(c), do: l; def f(l), do: l` and read the second clause's head type.

## 7. Open decisions for the user

1. Positional precision beyond the head (B or depth > 1). Neither ticket needs it, and I found no lib site that does. Leaving it out is a scope cut and needs authorization. Probes f and g show what it would buy.
2. Whether the one-head runtime test should read `head` instead of `elem`. It is sound either way. It changes the one-sided-filter law's text (`dispatch-matrix.md:712-725`) and needs its own proof.
3. Option C (pair plus recursion) is the only design with no cap. It needs a prototype to price. I would not start it under these tickets.

## 8. Order of work if A is accepted

1. Failing tests first: probes a-e as fixtures, `hd([])` three-path, and types unit tests for `cons`, meet, difference and emptiness with a head.
2. Data model and calculus (items 1-12), canon-gate green.
3. Builder (item 13) and `list_head_type` / `ListHead` reader (items 14-15). This closes fz-sc8.351.
4. `lift_projection_constraint` arm (item 16). This closes fz-sc8.353.
5. Keys (item 17), then the H5 measurement.
6. Docs (item 19).
7. Delete the stale "homogeneous" comments with the code that makes them false.

One ticket is one commit, so 3 and 4 are separate tickets that share steps 1-2. fz-sc8.353 must not start before step 2 lands, or two list representations will exist.
