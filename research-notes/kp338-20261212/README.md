# KP in 338 working states

[Binary transition table](machine.tm) · [Replay receipt](receipt.json) · [Independent graft and transition replay driver](verify.py)

Start in state 0 on a two-way blank tape. State 338 halts. The table has 676 arms, one halting. Its SHA-256 is e123856688b33eabbe23ba6e63b8fe10899485a872ed99852c713da3251b339f.

The target is classical Kripke–Platek set theory with Infinity, full set induction, bounded Separation and bounded Collection. The result is the uniform paper implication

\[
  \mathrm{EFA}+\mathrm{Con}(\mathrm{KP}) \vdash
  \forall b\ \neg\mathrm{Prov}_{\mathrm{KP}}
  (\ulcorner \mathrm{BB}(338)=\dot b\urcorner).
\]

The convention is first halting time and ordinary unrestricted first-order consistency. The [KP350 paper and its source checks](https://github.com/elliotglazer/busy-beaver/tree/77450d821cd2cfb3ef25f144534ccd460480517b/machines/kp350) supply the calculus, register operations and two arithmetic reductions.

## Why the replacement works

I kept the four logical heads and the entire ordered 14-clause term unchanged. The optimization used simulated annealing of a dictionary of repeated substrings in the two stack programs, followed by interval parsing with bounds on the depth and runs of address zeros. The 14 resulting trees in trees.json cover the same two groups of seven decoder prefixes. A compatible quotient then shares states across the occupied transition arms. Neither the dictionary search nor its score is a proof premise.

First, the replay expands the trees on the original instruction ports. It checks the order against all 98 head operations and 573 gate operations. The separate link audit reconstructs every closed block by its donor instruction indices. Within a block the correspondence takes each instruction to the same local index at the new address. Successors equal to the block end relocate to the first instruction of the next block or the original exit, and surviving source edges into replaced regions land on their new entries. The audit checks all 7,152 sites and 9,832 successor entries. Thus corresponding sites act on precisely the same registers, preserve each test result and go to corresponding successors.

Second, the 421-control intermediate realization passes all 16,258 instruction and return windows. The register representation and both arms of every one of the 29 kernel controls are unchanged. The kernel contracts therefore extend the window computation to arbitrary register lengths. Every occupied arm, including the entire kernel and every startup move, is mapped by fold.json to an arm with identical write and direction and the mapped successor. All 707 such equations are checked. Induction on tape moves shows preservation of the whole tape, head and projected control. The two blank runs also reach matching frames after 44,269 moves. A negative control changes the first write and must fail.

The resulting correspondence is by finite address tables and a fixed local replay. Forward, EFA reads a supplied finite halting history, projects it to register events by the same bounded traversal as KP350, and relabels events by fixed indices. The donor proof printer yields an ordinary KP refutation. Reverse, KP runs the same refutation compiler, uses the same enumeration, and realizes the resulting register run step by step. Every finite control dispatch terminates by the checked windows and the unchanged kernel. No variable-height proof search has been moved into EFA.

In EFA plus Con(KP), the forward direction gives nonhalting. A putative KP proof of a numeral value for BB(338) could be combined with the mechanically printable KP proof of survival through the proposed bound, yielding a KP proof of nonhalting. The reverse implication inside KP would then yield a KP proof of Con(KP), contrary to formalized second incompleteness. This reasoning is uniform in the numeral. The arithmetic calibration remains a paper argument.

## Replay

From this directory, use the root of the cited checkout for REPO.

    python -I -B verify.py REPO/machines/kp350/physical .

The script verifies the donor manifest, rebuilds the grafted program and its projection, compares the exact published bytes and prints the receipt. Use Python 3 with assertions enabled.

The [independent graph comparison](comparison.md) checks the four heads and the gate against the original calibration. It pairs each instruction with its predecessor by lexicographic rank and compares every edge in order.
