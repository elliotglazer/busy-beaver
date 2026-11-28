# Fused return and ordinary Con(Z)

Let H(t) assert that a complete blank-tape history of duration t ends at the designated halt, using the packed rectangles in the Z1618 paper. For each certified fused quotient in this directory, PRA proves that absence of such a history is equivalent to ordinary Con(Z). The proof uses the baseline's two primitive recursive witness maps. The following gives the two additional history transformations.

The source still has the 95 bit-stack instructions and the 5,862 ROM bits chosen for Z1618. The cold printer and converter construct the same stack file and guard from the blank tape in 69,377,315 steps. The working control at its end is the entry to the stack-machine header. The old and fused headers agree on the two-step boot, the address coding and every abstract stack operation. The binary stack kernel executes the same writes and moves inside the same four-cell windows under its valid stack-file invariant.

The seven-bit address in scratch identifies the current VM instruction. At a valid return, its low bit is three cells to the left of home. The old decoder reads this bit, preserves it and moves right onto the zero guard. The destination emitter writes zero on the guard, moves left, writes its own low bit and moves left again. The fused decoder reads the previous low bit, writes the destination low bit and moves left to the identical remaining emitter suffix. At that boundary the raw machines have the same head and tape. A halting return retains the original transition to the terminal label. The cold boot enters the full start emitter.

Every working return uses a pop or push successor of the instruction whose address remains in scratch. Enumerating those predecessor edges therefore covers all possible inputs for every working emitter. The cold start has an additional entry with zero scratch. The calibration permits all 128 scratch values on the full start emitter and on its partial reentry. It examines 297 emission cases, 187 returns and 816 stack-kernel cases. Its allowed-row set also contains the rows visited by complete cold replay.

A separate integer-bitset implementation in compare.mjs runs the old and fused headers from the completed stack kernel of each instruction through the successor's completed address emission. It checks both endpoints against the successor's actual address, home position and stack-operation dispatch control. The check covers all 187 cases, including the unique halt, and compares the two kernels on all 816 physical windows. The startup control and the cold prefix are compared separately. Each local run stays inside its bounded comparison window, so an arbitrary exterior tape is preserved.

At a synchronized return with a working destination, the old path takes exactly two additional steps. These are the guard excursion. At the halt, the paths have equal lengths. Consequently, an old blank halt of duration s yields a fused blank halt within s steps, and a fused blank halt of duration t yields an old blank halt within 3t steps. Both claims follow by induction over the finite run, using the shared stack invariant and the local cases above. Bounded replay constructs every row of the target rectangle through its first halt. The finite run can itself be used to count synchronized macro boundaries in PRA.

Finally, check_fused.py verifies each allowed raw transition against the literal quotient and its map. It compares write, direction and destination, checks the initial control and all working images, and preserves the distinct halt. It rejects a change to the first write. A legal raw run projects step by step with its tape and head unchanged. Given a quotient halt history, replay raw for that duration. Raw legality and the projection equations force the two deterministic histories to reach halt together. Composition with the baseline history transformations proves both ordinary consistency implications in PRA. This is a paper argument with executable finite checks.

## Reproduction

Keep the adjacent z1618-20261127 and efa-fused-20261127 directories at their indicated paths. Run the following in the z-champion-next directory with Node.js and Python 3.

```sh
node fused-fold.mjs
node fused-hill.mjs
python polish.py
node compare.mjs
python check_fused.py fused
python check_fused.py fused-hill
python check_fused.py polished
```

The frozen 1,613-state milestone uses raw.mjs, fold.mjs and verify.py with the original header. Fold-order optimization for the fused machine emits separate results at each stage. All state counts exclude the single halt control.
