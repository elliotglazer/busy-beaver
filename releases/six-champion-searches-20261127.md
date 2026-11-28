# Six champion searches and the BB(192) metatheory question

| Theory | Smallest table supported in this pass | Scope |
|---|---:|---|
| B | [75,325](../machines/q75325/README.md) | Ordinary Con(B) and Con(Q), with B's segmented halting predicate. The ordinary full-history version remains open. |
| EFA | [1,734](../machines/efa1734/README.md) | Direct ordinary EFA consistency, with full histories in EFA. |
| SEFA | [322](../machines/sefa322/README.md) | Ordinary proof comparison at paper level. The exact calculus now has a checked 181,513-line proof of the tower equality guard. |
| PRA | [235](../machines/pra235/REVIEW-STATUS.md) | Ordinary consistency at paper level, finite implementation replayed. Three smaller tables failed on the same physical branch. |
| PA | [184](../research-notes/pa184-decoder-20261127/RESULTS.md) | Direct ordinary consistency in PRA. Neither bounded decoder substitution search found an improvement. |
| Zermelo | [1,480](../machines/z1480/README.md) | Direct ordinary consistency of Z. The reviewed parent uses PRA; a new paper argument supplies elementary bounds for flat Hilbert proof codes. |

## What the ZF192 theorem gives about determination

For ordinary provability in T = ZFC let D mean that there is a numeral k and a T-proof of the sentence BB(192)=k. Here BB is maximum halting time and the numeral is substituted into the formula before forming its proof predicate. The claim concerns individual numerical theorems.

Explosion gives not-D implies Con(T) already in elementary arithmetic. For the other implication, fix a literal witness machine M of at most 192 states. A bounded computation can construct and verify all rows of its first k moves. When it survives those moves, weak arithmetic can print a T-proof that it has not halted by k. Appending this and the numerical upper bound to a supplied T-proof of BB(192)=k gives a T-proof that M never halts. The construction is elementary in k and the original proof code for ordinary flat encodings. No witness for the machine attaining the bound is required.

Consequently a sufficient weak-base lemma is that Con(T) implies simultaneously that M has no halting trace and that T has no proof of its nonhalting. The stronger assumption that T is arithmetically Sigma-1-sound is unnecessary here. In the usual external metatheory, Chang's ZF192 result supplies both conclusions for consistent ZF. Relativizing ZFC proofs to the constructible universe transfers arithmetic consequences from ZFC to ZF. Thus the external biconditional follows. [Chang's stated result](https://raw.githubusercontent.com/jamesyc/BusyBeaver/main/ZF192/README.md)

The reviewed ZF192 paper uses soundness of its calculus in models of ZF, a marked interpretation, an auxiliary arithmetic theory and Gödel's second incompleteness theorem. It proves the external result in Lean; it does not state the displayed determination biconditional as a theorem of SEFA. A sufficient next internalization is a SEFA proof that the above two conclusions follow from consistency, including the needed proof-notation and constructible-universe transfers. A SEFA proof equating machine nonhalting to ordinary consistency would also suffice, but is stronger than this particular application requires. [Archived construction](../machines/zf192/zf192.tex)

Ordinary proof calibration and BB determination are separate from proving the actual value or the machine's nonhalting unconditionally. Finite machine size alone supplies no common metatheory for all champions.