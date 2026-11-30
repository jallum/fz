# nd60: why one fz2 binary gives two compile outcomes on fixture 01860 (paper, written before any run)

Base: plain develop 0f0f8ba32 in worktree /Users/j5n/Workspace/nd60.

## Hypotheses
- H1: hash-map/set iteration order (std RandomState: per-process random seed) in compiler2 picks job or member order.
  Prior 45%. Signature: outcome varies run to run even single-threaded; fixing the seed (or replacing with ordered maps) fixes it.
- H2: thread scheduling: parallel workers finish in different orders, so an order-dependent fold sees different inputs.
  Prior 35%. Signature: single-worker run is deterministic; same-seed runs still vary with workers>1.
- H3: pointer/address-keyed ordering (ASLR). Prior 5%. Signature: ordering keyed by address; varies even with fixed hasher and 1 worker.
- H4: environment/time budget. Prior 5%. Signature: outcome correlates with wall time / load.
- H5: other. 10%.

## Separating tests (planned)
1. 20 runs, classify by fold count (type.clash_folded) and user CPU -> mode frequency.
2. trace each mode; first divergent event -> code that chose.
3. 1 worker knob (if any) -> separates H2 from H1/H3. Fixed hasher seed -> separates H1 from H3/H4. Re-run under `taskpolicy`/load only if needed for H4.
4. scratch fix, 20 runs.

## Mundane causes (coordinator, fz-9zq.59) -- checked before batches
(a) Truncation: source /Users/j5n/Workspace/fz-791-on-23/fixtures/01860_...fz is staged-new (A), no commit touches it (`git log -- file` shows d02ff57e0 = HEAD of that worktree, which only adds it); 82700 bytes; copy f.fz cmp-identical, 82700 bytes [M]. Re-checked before each batch.
(b) Gatekeeper: first launch of a fresh binary discarded; census uses warm runs only.

## Census 1 (base binary nd60 @0f0f8ba32, interp 01860, warm, `fz2 --emit=stats`; census.sh) [M]
20 runs: user 7.4-8.0 s x12 (slow), 1.47-1.54 s x8 (fast). Slow 60%, fast 40%. Times are tightly clustered inside each mode -> two discrete outcomes, not a continuum. Warm-up run (discarded) was slow, 27 folds. All 20 end in return-did-not-converge. (fold count column filled from stats in later batches)
Foldhash is the compiler's hasher: src/fast_hash.rs says tables are "seeded randomly when built". No thread spawn in compiler2 (grep: only runtime/codegen threads). So H2 (threads) is already improbable by reading [R]; H1 is by design.

## Results (all [M] unless tagged)
Census 1 (20 warm runs, unseeded): slow 12 (60%), fast 8 (40%). Census with FZ_HASH_SEED shim (seedshim.diff): each seed is deterministic (2 runs each), seeds 1,3,4,10,12 slow, 2,5,6,7,8,9,11 fast. -> H1 CONFIRMED (hash seed); H2 refuted (no compiler2 threads; same seed same mode); H3 refuted (ASLR varies, fixed seed fixes); H4 refuted (timing-independent, load-independent).
Truncation/Gatekeeper: f.fz cmp-identical to source, 82700 B, checked before each batch; fresh-binary warm launch discarded.
Canonical comparand: `interp` output of a fast (seed 2) and slow (seed 1) run is byte-identical, 9836 bytes, same error at OtpJSON.continue/7, same final type, "grew for 16 rounds". Only root 0 differs in job count (2044 vs 2356); all other 29 roots have equal job counts. Folds: 13 vs 27, all in root 0.
First divergence in the job trace (t1 fast vs t2 slow): job #13845 (0-based): after AnalyzeActivation f936@6994 completes, fast runs f915@7027, slow pops f915@7027 and parks it (`job.reparked`, park=read), runs f909@6994 instead. Earlier events differ only by list order.
Decision: Drive::pop_runnable (src/compiler2/drive.rs:1096-1103) -> concluded_answers_missing(job, work_graph.reads(&job)) (drive.rs:1124-1137). For f915's read ReturnType(f917@7037): fast => AnswerUse::Partner, slow => AnswerUse::Wait.
Cause: concluded_answers_missing iterates a HashSet<FactUse> (the job's reads; also waits_for().uses(), a HashMap key iterator) and calls answer_use -> Scheduler::partners (crates/fz-engine/src/scheduler.rs:872-893), which MUTATES the groups (Groups::join, groups.rs:97) when it finds a wait path (Groups::wait_path, groups.rs:165). Which producer is asked first decides which group forms (seen: producer f917 path [907,902,931,911,917] vs producer f916 path [907,906,902,931,911,917,916]); later partners() calls see that group. So the group membership, hence Partner/Wait, hence park/run, is a function of hash order.
Refuted en route: StandingWaits::producers() HashMap order (waits.rs:74) / first-path DFS in wait_path: making answerers a Vec (fix-waits-vec.diff) and making wait_path return the union of all paths in canonical order (fix-waitpath-allpaths.diff) left the seed->mode map unchanged.
Fix: sort the reads in concluded_answers_missing (debug-and-sortreads-drive.diff, ascending Debug string): 12 seeds x1 and 20 unseeded runs: ALL slow (27 folds, ~7.4 s). Descending (debug-and-sortreads-REVERSE-drive.diff): seeds 1-6 all fast (13 folds, 1.6 s). Mode = the order in which a reader's concluded reads are asked.
