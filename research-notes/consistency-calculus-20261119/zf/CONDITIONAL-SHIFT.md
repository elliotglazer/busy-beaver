# Conditional top transfer and revised observation

No table in this packet is an accepted consistency machine. The smallest
table that passes the complete source/runtime check has 209 working states
and halts on blank tape after 44,767 steps. The qualified count remains 207.

Write T for top, W for stack, D for the parameter register, H for cache,
and S for scratch register 6. The proposed Shift selects T when H is zero,
and selects H otherwise. AX and MP have H=0 before their implicit Shift,
so this transfer preserves their outputs. Root developed a proof-word
compiler for these changed commands. That mathematical comparison does
not repair the finite blank initialization.

## Literal measurements

Every passing runtime row below includes every source instruction, both
decrement outcomes, arbitrary valid register files and gaps, and the
interior decoder calls made by arithmetic. A blank halt rejects the table
despite this warm-frame verification.

| Table stem | States | Runtime cases | Interior entries | Blank result |
|---|---:|---:|---:|---|
| conditional-shift-before-clear-56-215 | 215 | 5,656 passed | 8,698 | Halts at 45,651 |
| conditional-shift-weak-before-clear-210 | 210 | 5,646 passed | 8,684 | Halts at 44,759 |
| conditional-shift-reuse-inc-209 | 209 | 5,646 passed | 8,684 | Halts at 44,767 |
| conditional-shift-reassociate-generic-210 | 210 | 5,646 passed | 8,684 | Halts at 44,745 |
| conditional-shift-cache-before-clear-212 | 212 | 5,645 passed | 8,682 | Halts at 44,759 |
| conditional-shift-mod4-sixzero-218 | 218 | 5,639 passed | 8,676 | Halts at 42 |

The corresponding `.tm`, `.sites.json`, `-receipt.json`, `-physical.json`
and `-interior.json` files identify the exact artifacts. The consolidated
`conditional-shift-validation.json` binds the successful checks to their
actual table and source hashes. These are measured examples, not lower
bounds on their respective protocols.

## Three exact-one variants

The strong-guard tail leaves selected top and H=t+h, with S=0. The
unchanged root code tests H=1, clears H, and pops W into H. Its exact
observation remains t+h=1. Six closed source implementations were checked
on all t,h from 0 through 8. Their direct donor prices range from 215 to
218 states. `conditional_shift_compile.py` records them.

The weak-guard tail first decrements H. If H was zero, it skips the old
entire transfer tail and leaves T=t,H=0,S=0. Otherwise it restores H and
runs the original tail, giving T=h,H=t+h,S=0. The old root guard therefore
observes precisely t=0,h=1. A final proof-word observation macro can put a
derived contradiction in this configuration. The exact source is
`CD5; if positive then CI5; oldTail`, with the conditional represented by
the source tree rather than a new instruction. It has 12 instructions.

The cache-only tail instead discards old T before copying positive H.
It leaves H=h, so the old guard observes precisely h=1. The scratch-free
clear-top loop is two instructions. Its initial 211-state assembly reused
native100, whose decrement action is tied to its old address. Full replay
rejects that reuse. Replacing it by a context-independent loop costs 212
states and passes full replay.

These endpoint claims follow universally from the decrement-loop
invariants. The 81 finite checks per tail are calibration, not the proof
of the universal statements.

## Address-sensitive savings and failures

The weak 210-state assembly can reuse native43 for its new CI5 leaf.
That donor has the needed address suffix and full replay passes, giving
209 states. Using it for the new CD5 leaf instead performs the wrong
register operation. Both the 209-state decrement-only reuse and the
208-state combined reuse fail at source site 4328.

Moving the global CI6 into the tail suffix preserves every source CFG
edge and gives the CD5 leaf the suffix needed by native43. It then needs
a separate CI6 leaf. The generic version costs 210 and passes. Attempts
to reuse native12 or native58 for that increment fail at its new site.
These are three explicit trials, not an exhaustive donor search.

## Membership observation

Root supplied a distinct ZF-internal justification for observing cache
codes congruent to 1 modulo 4. These encode membership atoms. A theorem
of this form must hold under every assignment in a ZF model; assigning
one set to every free variable contradicts Foundation. This justification
uses the accepted model comparison inside ZF. It is not an assertion that
an odd code alone is contradictory: reflexive equality codes are odd.

The observer operates on the cache-only tail, so it tests original H.
Testing T+H modulo 4 would be unsound and is not the compiled candidate.
The root scratch-flag increment is removed because the new observer does
not use that flag. Its seven source instructions at local addresses are:

```
0000  CD5
0001  CD5
001   CB1
01    CH
10    CD5
110   CD5
111   CC3
```

For inputs 0, 1, 2 and 3 it respectively exits, halts, exits and exits,
clearing H when it exits. Inputs at least 4 subtract four and repeat.
This proves the exact residue behavior. The source check tested 0 through
32 and independently resolved the control graph.

The first simpler seven-instruction tree shortened the initial all-zero
address. It passed its register-level residue test but broke arithmetic
interior decoding. A bounded enumeration checked 1,723 closed trees and
leaf orders that keep the first global CD5 address at 000000. The tree
above was its sole survivor. Native94's existing CC3 shortcut still fails
at the new address, so the final 218-state table adds a fixed-suffix return
helper. All 5,639 full cases then pass, but blank execution halts at step 42.

## Scope and provenance

All changes are local ZF experiments relative to the pinned public207
table. No Lean build, remote compute, publication or contact occurred.
No process remains running. No broad fold search was added in this packet.

The exploratory `conditional-shift-mod4-219` stem was regenerated while
testing an unsuccessful guard placement. Its old physical receipt is not
bound to the regenerated table hash and is excluded from the consolidated
validation. It must not be cited as a passing or validated candidate.
