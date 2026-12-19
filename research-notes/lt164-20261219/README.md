# A 164-state bound for IΣ₁ + LT

[Transition table](machine.tm) · [Paper](LT164.pdf) · [LaTeX](LT164.tex) · [Eleven program words](word.txt) · [Proofs and replay archive](LT164-evidence.zip) · [Research notes](RESEARCH.md) · [Checksums](SHA256SUMS)

Let **LT** be the assertion that the first-row periods of the classical Laver tables are unbounded. Put $T=I\Sigma_1+\mathrm{LT}$. The [paper](LT164.pdf) proves in EFA plus ordinary consistency of $T$ that, for **every** $n\ge164$ and $m$, $T$ has no proof that $\mathrm{BB}(n)\le m$ with the numerals substituted. This excludes any exact numerical answer as well. The result concerns the usual step-counting Busy Beaver function.

## What the machine tests

Let $q(k)$ be the first positive level at which the period reaches at least $2^k$. Use $U=\mathrm{PRA}(q)$ with the least-witness axioms, primitive recursion relative to $q$ and quantifier-free induction in that language. Let $D$ mean that this table runs forever from the blank tape.

| Proving theory | Result | Sections |
|---|---|---|
| EFA | $D\leftrightarrow\mathrm{Con}(U)$ and $\mathrm{Con}(T)\to D$ | 3–6 |
| PRA, hence $T$ on its arithmetic interpretation | $D\leftrightarrow\mathrm{Con}(T)$ | 6 |
| EFA | $\mathrm{Con}(T)$ is equivalent to absence of numerical upper-bound proofs in $T$ at all sizes from 164 onward | 1–2 |
| EFA plus $\mathrm{Con}(T)$ | The same exclusion of upper-bound proofs for the theories below | 8 |

Section 7 proves that if $T$ is consistent, EFA cannot prove $D\to\mathrm{Con}(T)$. Section 2 explains why the fixed proof of that implication **in $T$** suffices.

## Conditional transfers

The additional assumption for all five transfers is **Con(IΣ₁ + LT)**. Section 8 covers ZFC with each of the following additions separately.

* A huge cardinal
* A Woodin cardinal
* The existence of zero sharp
* A subtle cardinal
* A weakly compact cardinal

The proof passes through ZFC + WA₀, with bounded Separation in the embedding language and pure Replacement. Arithmetic 1-consistency of this Wholeness theory suffices to exclude proofs of either outcome in that theory. This also gives the original BB(200) application. These transfers use [Hu's December 18 preprint](https://hexagonmath.org/pdf/2612.03816v1). The direct bound for $T$ does not depend on the reflection theorem. I3 proves LT, so this route does not give an I3 or I0 bound.

## Reproducibility

The transition rows are state, symbol read, symbol written, direction and destination. The working states are 0 through 163. Start at 0 on a two-way all-zero tape. State 164 denotes halt. The only transition to halt is from state 44 reading zero. Appendix A prints all 328 entries.

Unzip [the evidence](LT164-evidence.zip) and run the following commands from the extracted `LT164-evidence` directory. The first uses Python 3.10 or later with the standard library. The second adds Lean 4.35.0-rc3.

```text
python -B check.py
python -B check.py --lean /path/to/lean
```

The controller checks and the selected Lean endpoints pass. The full simulation, consistency comparisons and independence result are paper proofs. The evidence archive also includes a separate 167-state comparison machine used in the earlier construction paper. No search software is needed to replay the checks.

This AI-assisted construction uses the numerical controller lineage described in [the research notes](RESEARCH.md). No minimality claim is made.
