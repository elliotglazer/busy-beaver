# NF173, Counting182, and Cantorian Sets197

30 November 2026. This is a paper audit of the remaining comparison lemmas. The machine files are Svennik's pinned releases. An ordinary consistency sentence below excludes a first-order proof of contradiction, with unrestricted cuts.

| Table or application | Conclusion | Evidence |
|---|---|---|
| Pure NF173 | The blank machine halts exactly when pure NF has an ordinary refutation. | [Calculus, implementation and arithmetic transfer](family-audit.md#pure-nf173) |
| NF + full Counting182 | The corresponding equivalence holds for ordinary NF with full Counting. | [Counted interpretation and emitter](family-audit.md#full-counting182) |
| NF + unrestricted Cantorian Sets197 | The blank machine halts exactly when pure NF + CS has an ordinary refutation. Its consistency strength is ZFC with a separate axiom asserting an n-Mahlo for each n. | [Atom removal and the lower interpretation](cs197-comparison.md), [uniform product filter](A31-uniform-filter.md) |
| Mac Lane, using the literal NF173 | EFA + Con(Mac) proves that for every n, Mac has no proof of BB(173) = n. | [Finite-support audit](Mac173-actions.md), [outer and inner deductions](../efa-row-bounds-20261129/Mac173.md) |

For the 197-state result, the machine paper supplies the implications from consistency of pure NF + CS to nonhalting and from nonhalting to consistency of the weaker theory with atoms. The new comparison supplies the return implication. PRA is the metatheory for the comparison of **consistency sentences**. This audit does not identify the entire machine equivalence as an EFA theorem. For Mac, the object theory in the numerical unprovability assertion is Mac itself.

The 173- and 182-state packages combine a formally checked core with written arguments. The 197-state atom removal and the finite-support Mac transfer are paper proofs. The [earlier audit](family-audit.md) preserves the original limits on what was replayed. Its outstanding CS197 and Mac173 checks are addressed by the two supplements above. The two C₀198 implementations retain their published bounds between Con(NF) and Con(NFU + Infinity). Neither this comparison nor the C₀ table replays establish a converse for that weaker theory.

[NF173](https://github.com/wlad-svennik/notes/tree/531645423e75a85b9af277d36672674fbf265dc6/nf-bb173) · [Counting182](https://github.com/wlad-svennik/notes/tree/531645423e75a85b9af277d36672674fbf265dc6/nf-axcount-bb182) · [CS197](https://github.com/wlad-svennik/notes/tree/531645423e75a85b9af277d36672674fbf265dc6/nf-cs-bb197)

## Replaying the physical checks

On Linux with Python 3.11 or later, run `python3 replay_linux.py cs197 --output-dir /tmp/cs197-replay` from this directory. The wrapper checks the SHA-256 of the tracked upstream archive before it runs the bundled checkers. The publication replay agreed with [the archived receipt](cs197-receipt.json) on every field except elapsed seconds. It checked 394 transition arms and 5,750 symbolic phase domains. The startup checker separately verified 72,014 steps from the blank tape. Use `nf173` and `count182` for the default upstream Lean and physical replays. For either C₀198 implementation, select `c0` and supply the upstream release with `--archive`; that invocation checks both variants.
