# Findings

The bounded dense-loader comparison of eleven phrase counts, with two widths per body, produced an unchanged-VM 1,969-state intermediate. Its complete source/table and trial data remain in efa-optimizer3-20261127. This established that the phrase count best for the older loader was not best for the dense loader.

The new reduction changes only fixed-goal construction. Rather than print the goal with 23 separate push instructions, a leading ROM pseudo-record builds it using the existing literal interpreter and G transfer. Setup enters this record directly. Every true proof-search dispatch skips it before user selection. The unchanged 61 clause records and their 4,422 primitive operations follow it exactly. The extra record is 40 bits and contains no P, C or Q.

At matching phrase counts the VM loses 14 instructions. Four phrase settings with two widths each were compared for this prototype. Six phrases and width eight win at 1,922 states; two phrases give 1,924. No open-ended optimization remains in the final build.

The new obligations are setup with empty input/goal/work words, bootstrap data preservation, the nonempty fixed goal before E dispatch, unconditional skip preserving all input and pool fields, and exclusion of the pseudo-record from proof extraction. These are proved explicitly and exercised by 20 dedicated bootstrap-and-skip cases and 30 reset continuations. Old counter/cursor fragments cannot leak into a later trial.

R=7252, N=121, K=366. The trial bound uses L+4 to count the extra setup explicitly. Forward time is B+2+2^(L+1)U(L). Reverse expansion is bounded by B+2+100(t+2)(7264+t+40), with B=106149051. All remain elementary. Histories are complete literal rectangles with the established twelve-bit controls.

The physical proof has a new exact prefix and row mask. The complete constant startup has 106,149,051 transitions; the two boot steps follow. The initialized file has 7,264 logical symbols at head -7277, with 911 harmless ones beyond the left guard. The replay checks 3,925 covered action equations, all 1,922 working images and one halt row. This is independent of the coverage generator but uses the same pinned raw compiler.

The source proof, rather than finite testing alone, supplies the arbitrary-tree, arbitrary-field and arbitrary-file assertions. This packet does not assert a Lean result or claim the smaller historical EFA303 has been internally calibrated.

All predecessor freezes remain read-only. The old pending apply_patch target EFA-POOL-BOUNDS.md is outside this packet and was not restarted. No Git writes were made.