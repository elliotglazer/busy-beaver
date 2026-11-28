# SEFA proves numerical independence at 191 states

SEFA proves that neither EFA nor IΔ₀ + Ω₁ proves an exact numeral value for BB(191) or BB(199). The same proof works for each fixed larger state count. This is a paper theorem for ordinary first-order proofs with cuts and full blank-tape computation histories.

[Complete manuscript (PDF)](bb191.pdf) · [TeX source](bb191.tex) · [Proof outline](BB199-pointed-adjunction.md) · [191-state table](../pointed-adjunction-20261128/machine-191.tm)

EFA proves that an ordinary Robinson-Q refutation would make this particular machine halt. In the opposite direction, a halt would furnish an ordinary EFA refutation. SEFA can therefore prove that the machine runs forever. A numeral Busy Beaver upper bound proved by EFA would let EFA certify nonhalting and hence prove Con(Q). The fixed interpretation identified by Visser lets SEFA prove that no such EFA proof exists. An ordinary proof in B would translate into EFA.

## Reproduce the computer checks

From this directory in the complete repository, run:

```sh
python -B reproduce.py
```

The script rebuilds the physical table, checks all contextual branches and unbounded-engine rows against the pinned donor, disassembles the register source, and compares with [the recorded output](receipt.json). The source checker rejects five altered programs. A separate negative control flips the first write of a temporary copy of the 191-state table and checks its rejection. The release run used Python 3.12.14 and Node.js 24.22.3. The physical inputs, standalone verifier and gate compiler are in the [November 28 construction packet](../pointed-adjunction-20261128/). A finite simulation alone would not establish independence. The manuscript supplies the register induction, proof transformations and elementary bounds.

## Release record

Version 1.0, 28 November 2026. Tag `bb191-independence-v1.0`. [Target and assumptions](PROJECT.md) · [Proof dependencies, source applications and review findings](INVENTORY.md) · [File digests](SHA256SUMS.json)

The verification follows Protocol A, edition 2, with author checks and additional same-family review. The tagged sources include the complete manuscript and executable implementation evidence. The proof uses published interpretation and reflection theorems and earlier pinned register-engine arguments. No end-to-end Lean verification is claimed. The biconditional between this machine's nonhalting and ordinary Con(Q) over EFA, and minimality of 191, are separate open questions.
