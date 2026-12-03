## Repeated frame fold on the #1276 draft

The kernel witness starts with an empty stack or one frame, pushes a second frame, and calls clash_fold. On 142b085fe, the first assertion that failed was the saved field after popping the marker. The initial flattening in clash_fold erased the stored tail. Walking stored head/tail coordinates and preserving exact alternatives when widening list summaries fixes the witness. Tests also exercise alternate tags with disjoint saved types, two different push depths, a tuple carrying the stack, the shortest observed nonempty frame, and a fixed frame beside a growing summary.

A separate source miniature wrapped a known frame in one binary-key cell and unwrapped it across calls. Both handlers received int | binary | :array | :object | [] before the single-cell constructor retained the existing prefix. The array handler now gets [], the object handler int.

On 00569 the first integration raised the 119-executable inventory to 125. The six surplus keys were in IO.inspect/1, Kernel.dbg/1, Kernel.inspect/1, and Kernel.fz_inspect/1. The recursive-member guard and probe_keys_as_itself bypassed the key's normal list-summary rules. Correcting both restored the existing pin of 119. No pin or fixture limit increased.
interp 0 0.85 
golden True
run 0 0.39 
golden True
build 0 0.43 
golden True

The three successful mode results above are the independent develop e7872c53b + p61/merge.patch control (FZ_P61=merge, local release smoke). For the verified draft alone and for the combined arm, the process either received SIGXCPU at 20 CPU seconds or reported its 15,000 ms compiler drive limit. In the completed drive-limit runs, the draft stood at 464 jobs with three pending and the combined arm at 496 with four pending. Do not interpret this as the difference between two versions of the same fixed point. Neither run reached one.
