# A 351-state machine for ZFC with a weakly compact cardinal

This is a smaller implementation of the [354-state construction](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/weak354/wc354-proof.md). The [transition table](machine.tm) starts in state 0 on blank tape, uses 0 through 350 as its working states and has its sole halting arm at (156,1). Its SHA-256 is 34ccffdbf7cb4d4fcaa9e56a07705c911fa429868c2a09377408fe3d488eaced.

## Logical change

Write E(F,x,y,c) for existence of an e in F containing x,y,c. The original local partition condition P(K,I) says that for every F there is a t in I and a set H such that every x in K belongs to some y in H intersect K, and for every x,y in H, if E(F,x,y,z) for some z in I then E(F,x,y,t). The additional sentence asserts existence of I such that for every u some K in I satisfies both the implication u in I implies u in K and P(K,I).

The 293-operation version prints the very same sentence with these changes.

1. The membership restrictions for z and t are the last conjuncts of their existential bodies. Commutativity suffices.
2. Put D = P(K,I) and (u in I implies u in K), in this order. The K clause is printed as the negation of "for every K, D implies K is not in I". It is classically equivalent to existence of K in I satisfying D. No quantifier moves across a free occurrence of its variable.

Thus each replacement has a fixed proof in classical first-order logic, in both directions, and the two theories have elementary proof conversions even on unrestricted ordinary derivations. Use unchanged the forward interpretation of the local partition condition in ZFC with a weakly compact cardinal and its converse by rank coloring and passage to L from the linked proof. No new choice assumption is needed.

## Implementation and arithmetization

In the native compiler replace the balanced association of the cached instruction blocks by their right-associated product. Each block is executed in the same order and finishes before its successor. Induction on the finite list of blocks gives unchanged composition of the register operations. The compiler checks the address restrictions again and independently decodes the emitted formula with bound variable indices. The guarded schema, Foundation clause, interpreter and proof search algorithm are inherited. Depth 85 and maximum zero run 7 satisfy the same bounds 94 and 7 as before.

The shared-window decoder verified 401 contexts. The SAT search found a [projection](projection.json) on the certified source states. For every live source arm (q,b) producing (w,d,t), the output row at (pi(q),b) gives (w,d,pi(t)), with halting mapped to halting and pi(0)=0. The verifier recomputes all 707 live arms from the donor and checks every equation. It also checks graph reachability, rejects a flipped initial write and compares 127 startup frames through step 149047. The finite decoder check covers all reachable contexts independently of this prefix test.

Consequently induction on a run preserves the full tape, head and projected control. These fixed finite checks and the local proof substitutions are elementary. In the numerical Busy Beaver argument for T = ZFC plus a weakly compact cardinal, T can use the same internal refutation-to-halting proof with the substitutions above. In EFA the fixed proof can therefore be appended to the same numerical-bound-to-contradiction proof transformation as before. In particular EFA + Con(T) proves that for every n, T has no ordinary proof of BB(351)=n. The proof uses the source construction's metamathematical premises and makes no assertion of minimality or of two-sided independence of a halting sentence under consistency alone.

## Independent replay

Set CHANG_REPO to the local jamesyc/BusyBeaver checkout containing 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc. Run python -B verify.py PATH_TO_I0_NATIVE with the path to [the donor compiler](https://github.com/elliotglazer/busy-beaver/tree/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/efa-row-bounds-20261129/i0-native). No SAT executable or solver verdict is needed. The [receipt](receipt.json) records the expected outputs. Recipe parameters are retained solely for provenance.
