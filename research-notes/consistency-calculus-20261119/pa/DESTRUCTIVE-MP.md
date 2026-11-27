# Destructive consequent transfer in MP

Replacing MP's restoring copy by a destructive transfer shortens its source routine, but the literal table grows from 196 to 197 states. The modified source and physical implementation pass the checks below. This is a conventional construction argument conditional on the pinned original PA196 runtime and numerical-calculus proofs, awaiting independent review. It is not a state-count improvement or a new Lean certificate.

## Source change and arithmetic contract

Start from `no-success-push-original.sites.json`. Its successful MP branch enters source 3773 with T=0, D=d, H=0 and both scratch registers zero. W and all unrelated registers are arbitrary. The seven instructions at 3773 through 3779 restore D after copying it into T.

Replace that closed subtree by `(CD4, (CI1, CC2))`. The four resolved control edges are:

- At 3773, if D=0, exit to 3776; otherwise decrement D and enter 3774.
- At 3774, increment T and enter 3775.
- At 3775, jump to 3773.

After k positive iterations, T=k and D=d-k, with all other registers unchanged. Thus exactly 3d+1 source steps send `(T=0,D=d)` to `(T=d,D=0)`. This is an ordinary induction on d, formalizable in PA. The old success entry contract provides precisely the required initial T=0 and zero scratch values.

All 4,924 surviving source edges outside that seven-instruction interval agree under renumbering, and the new loop contributes four checked edges. No surviving edge entered the interior of the replaced interval. Both source path resolvers give the same graph. The new source has 3,789 instructions, maximum depth 38 and maximum zero run 6.

## Literal implementation and checks

The original table contains a pure CD4 entry at native state 144 and a pure `(CI1,CC2)` body at native state 57. Add a new state 1368:

```
1368 0 0 R 144
1368 1 1 R 57
```

Redirect native row `(164,1)` to state 1368, preserving its write-1/right action. Source context `10101011` is the sole decoder use of state 164, so this targets only the intended success branch. Every arithmetic-runtime row and the original CC3 return remain unchanged.

The literal artifact is `destructive-mp-197.native.tm`, SHA-256 `b5f5d208a29de34d6c7eef7a3d661474d39fff869fe61ea5eabc0d11a045eab8`. It has 197 working states and 394 transitions. The source SHA-256 is `aaecb41bc4239bf2a7e802f791cb312076005e0d7454c565bfb17a7cb34000a1`.

All 4,929 symbolic primitive cases pass, covering every source instruction, both decrement branches, arbitrary registers, arbitrary natural padding, and interior decoder reentries. The arithmetic routines use their pinned original contracts.

At 58,154 blank steps the machine reaches exactly the original full tape configuration: state 84, head -2, and the same 66 marked cells. Row `(164,1)` is never used before that point, so neither the changed target nor new state affects initialization. A separate 120,000-step bounded run also did not halt; this longer run adds no correctness claim.

## Command and proof-word comparison

Successful MP now sends a store with `I(t,d+x)=h` to `(d+x,w,0,0)`. Failed MP, AX and Shift have their original PA196 effects.

Soundness follows from the same premise derivations. Successful MP derives its consequent and preserves the stack; the cleared H cache contains the fixed theorem code 0. D is numeric bookkeeping and needs no proof annotation.

The old PUSH, POP, DISCARD, offset, axiom-selector and generalization words remain valid. Their uses of MP all take the failed branch, as shown in `NO-SUCCESS-PUSH.md`. Hence the only modified compiler case is modus ponens.

Given compilers for I(a,b) and a that preserve an arbitrary stack w and finish with zero caches, use

`Comp(I(a,b)); PUSH; Comp(a); PUSH; Shift; Shift; MP(b)`.

Immediately before the last three commands, the store is `(0,[a,I(a,b)]++w,0,0)`. The first Shift loads a into H. The second either halts early if a=1, or puts a into T and I(a,b) into H, leaving w as the stack. Successful MP then returns `(b,w,0,0)` directly. No padding zero or final POP is required.

Induction on finite derivations therefore gives the old compiler invariant. Appending Shift to a compiler for code 1 halts. Prepending the unchanged PUSH normalizes arbitrary incoming caches and supplies an AX-first word for the pinned enumeration proof. All word constructions are primitive recursive. The same internal PA comparison with ordinary Con(PA) follows, conditional on the pinned original numerical-calculus equivalence and scheduler proofs.

## Why the state count grows

The old seven-instruction copy is shared at many other source occurrences, so removing this one use frees no physical state. The new transfer direction had no existing decoder subtree. Its source DAG has 183 nodes, one more than the previous source's 182, despite four fewer instruction occurrences.

The bounded allocator considered only the new state 1368. It tried assigning it to each existing decoder state, first retaining either state's rows and then allowing any transition already used for the corresponding read symbol. It exhausted 3,369,128 candidate assignments. Fourteen reached a full comparison against all 9,373 arbitrary-tape decoder cases; none passed. The search took 12.7 seconds and did not hit its 60-second deadline.

This excludes that allocation family only. It does not prove a global lower bound. The best accepted count in this work remains 196, and the target of at most 191 states is unmet.
