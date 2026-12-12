# An I₀ machine with 468 working states

This is a local simulation of [James Chang's direct ZFC + I₀ machine](https://github.com/jamesyc/BusyBeaver/tree/e8013f2f3288098361f53018b7e8e576ac9b1f9b/I0-469). His source table is included under its MIT license. Use exactly his theory, blank tape and halt convention. Run `python check.py` with stock Python 3 to verify the finite calculation. SHA-256 with LF line endings for the new table is `34178b7eb1c8cda4ad231727cb2374a154c1b7a7515b5b2d148633ab5863bbb8`.

## Local proof

Use old state names throughout the argument. Identify 55 and 32, calling their image M. Subtract one from every number above 55, including the separate halt label. Apart from relabelling, retain every transition whose source differs from 55 and 32. In old names M on 0 writes 0 and moves left to 402. M on 1 writes 1 and moves left to 56.

There is exactly one incoming transition to each of the two old states. State 39 reading 0 enters 55 after writing 0 and moving right. State 19 reading 1 enters 32 after writing 1 and moving right. Thus in the original computation the bit immediately left of the head at either state identifies which state it is. No assumption on proof syntax, initial registers, or other tape cells enters this fact.

| Original state | Left bit | Scanned bit | New path, in old names | Final action on scanned cell |
|---|---|---|---|---|
| 55 | 0 | 0 | M → 402 → 113 → 22 | 0R22 |
| 55 | 0 | 1 | M → 56 → 75 → 74 | 1R74 |
| 32 | 1 | 0 | M → 402 → 243 → 45 | 0R45 |
| 32 | 1 | 1 | M → 56 → 76 → 40 | 0L40 |

In every line the first move preserves the scanned bit, the second preserves the left bit and moves right, and the third implements the original transition. Each path uses only these two cells and avoids halting before its endpoint. Elsewhere take a single step. At simulated boundaries the entire tapes and head positions coincide and states correspond under the relabelling. Induction from the blank start proves the invariant. Conversely, since a block has length one or three, every finite new halting computation ends on such a boundary. Determinism gives the unique old computation leading to it.

## Transfer in elementary arithmetic

For old run length m, the new trace has between m and 3m steps. For new length n, n old steps suffice either to find the matching halt or to cover the new prefix by blocks, contradicting a spurious halt. The simulation in either direction uses at most 3(n+1) steps on an input length parameter n and a tape window of radius 3(n+1). Explicit rectangular history codes have O((n+1)^2) bits. Their construction, checking, and bounded induction are available in EFA. Thus EFA proves the two halting assertions equivalent, and the same proof can be used inside the specified ZFC + I₀. A proof there of nonhalting for 468 would give one of nonhalting for 469 by a fixed proof append operation.

Use [the existing EFA argument for 469](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/rank-embeddings-469-276.md#i0-at-469) for the specified proper-ultrapower version of I₀. Its two proof transformations apply as follows. From a 468 halt, recover the old first halt by the bounded scan above, then use the old halt-to-refutation printer for the ordinary target theory T. In T, prepend the fixed implication from nonhalting of 468 to nonhalting of 469 to the old derivation of consistency. The latter implication uses the original search and model recovery inside T. No uniform bound in EFA on that recovery is required.

Consequently EFA + Con(T) proves that the new machine does not halt and, by the same formalized second-incompleteness argument for T, that T cannot prove its nonhalting. For any proposed numeral n, EFA computes the finite n-step trace and prints its object-theory verification, which combines with an exact step-count BB(468) = n proof to prove nonhalting. This contradicts inherited nonprovability. Hence EFA + Con(T) proves for all n that T has no proof of BB(468) = n. No claim about exclusion of every false existential sentence by consistency is needed. This is an independently checked finite reduction and a paper proof, with the original metatheoretic argument as a dependency. It does not extend the original Lean development.

The [paper proof for the predecessor](../rank-embeddings-469-276.md#i0-at-469) supplies both inherited inputs, including elementary extraction from a supplied halting history and the fixed implication in the object theory. The simulation above composes with those two transformations separately.
