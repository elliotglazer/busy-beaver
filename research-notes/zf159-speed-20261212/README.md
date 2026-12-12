# Direct ZF machine, 159 working states

The table in fast159.tm keeps all 159 working states and the same halt convention. I did not obtain 158. I improved time to the clean machine frame from 42,726 to 40,684 physical steps, a 4.78% reduction. For the 3,269 complete dispatcher branch tests, including the stop and three off-list positive returns, finite control takes 394,016 total steps versus 398,248. The maximum falls from 159 to 157. No individual branch gets slower. These sums count each possible branch once and exclude the unbounded register excursion. They are a regression metric, not the runtime of the whole search.

Run `python -I -B verify.py` in this directory with the [original ZF159 directory](../zf159-20261210) beside it. The verifier uses the predecessor checker for a second readback and compares both the [new table](fast159.tm) and its compact encoding. The file sweep159.txt isolates the first two changes. See the [ZF159 transfer](../December-11-bounds.md#zf159) for the original logical result.

## Proof of preservation

The only change in the unbounded register component is row 6 on 1. When the sweep enters configuration 0 [6] 1, the old moves are

    0 [6] 1  →  [6] 0 1  →  0 [5] 1  →  [2] 0 1 .

The replacement goes directly to [2] 0 1 in one step. Every entrance into 6 in the replacement comes from 4 writing 0 and moving right. Thus the left neighbor is 0 each time. Conversely, expanding each shortcut restores the old three steps exactly. This also proves the former loop invariant on arbitrary register lengths.

In the finite return window, the replacement of 28 on 0 by 1R28 abbreviates the following old segment.

    1 [28] 0  →  [27] 1 0  →  1 [27] 0  →  1 1 [28] .

The left-neighbor hypothesis follows from the two incoming arms, 27 on 0 and 28 on 0, both writing 1 and moving right. The remaining eighteen substitutions are checked directly against the original register graph. From blank we run until the exact clean frame with pad length 91, H equal to 2, all other registers zero, head −8, state 88 and the old 48-bit word. At every one of the 2,278 dispatch words the original and changed machines have the same outgoing register operation and exactly the same successor windows on both branches. The guard analysis and all 280 independent whole-tape push tests pass. The arithmetic simulation above handles every length, independent of these tests. The same halt arm occurs two defined steps into site 7.

Thus a halt from blank in either machine translates to a halt in the other. More precisely the first clean frames coincide, and induction on dispatches gives the same register configurations and words. Each excursion is finite and terminates on the indicated boundary. There are no other stopping arms. The fixed finite readback and local shift proofs are formalizable in EFA, and translating a computation uses at most a constant multiple of its length plus a fixed prefix. Hence the two machine-specific implications used in research-notes/December-11-bounds.md transfer unchanged for ordinary ZF, ZFC and predicative NBG with global choice. This is a paper reduction to the existing proof and inherits its assumptions.

## State search

All 318 arms occur in the simulation including the clean-prefix trace and the arithmetic component. The new table survived a search of 96,267,079 local dispatcher trials with 279,527 full graph checks. This searched changes to one or two incoming or downstream arms of a candidate deleted state. The shifted macro synthesis also tested 56 possible changes to equivalent logical fragments in a four-new-node SAT model on the predecessor. No smaller table emerged. These tests do not establish minimality.
