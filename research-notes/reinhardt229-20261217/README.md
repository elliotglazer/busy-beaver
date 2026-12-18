# ZF with a Reinhardt cardinal in 229 states

[Transition table](machine.tbl) · [Extended TNF](machine.tm) · [Paper proof](reinhardt229.pdf) · [LaTeX](reinhardt229.tex) · [Research notes](RESEARCH.md) · [SHA-256 manifest](SHA256SUMS)

This lowers the direct bound from [273](../reinhardt273-20261217/README.md) to **229**. Let $T$ be ZFR, choiceless ZF with a designated total nonidentity elementary embedding of the universe into itself. Elementarity is for pure formulas. Separation and Collection allow the graph. Dependent choice is not assumed.

**Theorem 1.** In EFA plus ordinary consistency of ZFR, for every $n\ge 229$ and every $b$, ZFR has no proof that $\mathrm{BB}(n)\le b$ and hence no proof that $\mathrm{BB}(n)=b$, with the numbers inserted as numerals. The proof uses ordinary first-order proofs with unrestricted cuts.

## Which implications are proved?

Write $H$ for halting from the blank tape.

| Proving theory | Conclusion | Paper |
|---|---|---|
| EFA | $H\to\neg\mathrm{Con}(T)$ | §§2–5. A supplied halting history yields an ordinary refutation by a fixed-height elementary construction. |
| ZFR | $\neg H\to\mathrm{Con}(T)$, hence $H\leftrightarrow\neg\mathrm{Con}(T)$ | §§6–9. Nonhalting gives a consistent raw theory and an interpreted set model. |
| EFA | $\mathrm{Con}(T)$ is equivalent to the absence of numeral bound proofs in $T$ for all $n\ge229$. | §10. A fixed ZFR proof of the second implication suffices. |
| EFA plus $\mathrm{Con}(T)$ | The seven theories below have no such numeral bound proofs either. | §11. This part also uses the cited conservation manuscript. |

The converse $\neg\mathrm{Con}(T)\to H$ in EFA remains open here. Excluding even a ZFR proof of halting would require more than the consistency assumption used for the numerical bound. This is a paper proof with executable checks. There is no claim of full proof-assistant verification or minimality.

## Seven conditional uses

The same **229 assuming Con(ZFR)** applies to ZFC with each of $I_0$, $I_3$, a huge cardinal, a Woodin cardinal, $0^\#$, a subtle cardinal and a weakly compact cardinal. Each theory retains its own direct bound under its own consistency hypothesis.

The additional input is Theorem A and Appendix G of [Dependent choice and Reinhardt embeddings](https://github.com/elliotglazer/astra-6-3-math/tree/d290e0f2a78e527d6469440616fd3d61fc9b0606/reinhardt-dc). Section 11 explains the internal consistency proofs, including the proper ultrapower formulation used for $I_0$, and the elementary translation of a supplied numeral proof. The direct ZFR result is independent of this manuscript.

## Reproduce the table and checks

Use Python 3.10 or newer with assertions enabled. Set `UP` to a local copy of [maxilism's pinned predecessor directory](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) with its manifest and original LF bytes. From the directory containing this README run

```sh
python -B verify.py "$UP"
python -B audit_frames.py "$UP" .
python -B check_folds.py "$UP"
python -B check_229.py "$UP"
python -B probe_229.py
```

The first command regenerates both table encodings and compares them byte for byte. Add `--emit NEW_DIRECTORY` to write copies. The pinned source and standard library suffice for verification. No SAT solver is required. See the [primary output](replay.txt), [whole-tape comparisons](frames.txt), [independent checks](independent.txt) and [SAT construction](SEARCH.md).

The binary table has 229 working states numbered from 0, with read-zero then read-one columns. Its only halt is in state 44 on zero. The SHA-256 of [machine.tbl](machine.tbl) is `d16cf84ac81efef5d87dd8169f9d4b8e8df630b18b6b7d9a6b96200fb993ae8a`.

## Attribution

This AI-assisted construction adapts [maxilism's R287](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The three-command calculus, fixed graph projections, certificate construction, decoder layout, shortened launch, additional checks and proof are documented here. The paper cites the [Cryptids ZF173 logical derivations](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/Cryptids/Semantics/Zf173/CGB2Core.lean) used in the proof.
