# What the signature clones buy on decoder 01972

Base 0627f6fcb, release diagnostic, exact golden. Counts below are calls to signature Clone. A list clone copies 16 inline bytes on this target. A tuple clone copies a vector of child handles. Counts do not imply equal CPU or allocation cost.

| Site | Tuple clones | List clones | Share of both |
|---|---:|---:|---:|
| Build union, intersection, or negation clauses | 172,208 | 2,576,172 | 51.926% |
| Construct recursive question key | 276,124 | 1,087,898 | 25.771% |
| Copy key into open-question table | 192,026 | 911,905 | 20.857% |
| Clone both operands before mutable intersection | 42 | 397 | 0.008% |
| Copy member before mutable normalization | 58 | 87 | 0.003% |
| Return owned descriptor from union/difference shortcut | 1,951 | 31,766 | 0.637% |
| Other callers | 12,078 | 30,147 | 0.798% |

The intersection operand snapshots address an immutable arena borrow overlapping a mutable operation. Clause constructors have shared borrows throughout and still clone because their result owns structural signatures. Recursive proof keys are also structural. The proof lookup takes ownership before it knows whether the key is already open. On a miss the open table clones the question a second time and the caller keeps the original for close. The proof scope matters for soundness. Owning two deep payloads is an implementation choice.

At teardown 2,479 tuple occurrences represented 987 distinct tuples (6,304 child slots vs 2,386 in the distinct shapes); 2,925 list occurrences represented 933 distinct list shapes. The two-operand miniature has equal structural signatures but separate storage for both the tuple and the list. In the provenance run, 556,328/654,487 tuple clones and 4,564,178/4,638,372 list clones matched an already-published shape. These are structural matches at time of use, not evidence that every scratch shape already carried an ordinal.
