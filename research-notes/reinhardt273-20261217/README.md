# A 273-state upper bound for ZF with a Reinhardt cardinal

[Machine](R273/machine.tbl) · [Extended TNF](R273/machine.tm) · [Construction and proof](R273/reinhardt273.pdf) · [What EFA proves and seven transfers](Arithmetic.pdf) · [Checks](R273/PROOF.md) · [Research handoff](RESEARCH.md)

Let $T$ be choiceless ZF with a designated total nontrivial elementary self-embedding of the universe. The elementarity scheme ranges over pure membership formulas. Separation and Collection may use the graph. The [project statement](PROJECT.md) fixes the proof predicate and machine conventions.

The paper argument gives, for ordinary first-order proofs with cuts,

$$
\mathrm{EFA}\vdash \mathrm{Con}(T)
\quad\longleftrightarrow\quad
\forall b\,\neg\mathrm{Prov}_T(\ulcorner\mathrm{BB}(273)\le\dot b\urcorner).
$$

The same statement holds with equality. EFA can translate a completed halting history into a refutation of $T$. To go in the other direction the argument uses a **fixed proof in $T$** that nonhalting implies its consistency. The full halting biconditional in EFA is left open. Ordinary consistency suffices for the numerical bound. Excluding even a $T$-proof of halting requires more.

## Conditional uses of 273

With the same assumption $\mathrm{Con}(T)$, EFA excludes proofs of numerical bounds on BB(273) in each of ZFC with $I_0$, $I_3$, a huge cardinal, a Woodin cardinal, $0^\#$, a subtle cardinal or a weakly compact cardinal. The direct bounds for these theories under their own consistency remain separate.

[Pages 3–4 of the arithmetic supplement](Arithmetic.pdf#page=3) check the transfer, including the proper ultrapower sentence used in I0-387. The argument uses Theorem A and Appendix G of [Dependent choice and Reinhardt embeddings](https://github.com/elliotglazer/astra-6-3-math/tree/d290e0f2a78e527d6469440616fd3d61fc9b0606/reinhardt-dc). That research manuscript supplies a proof of arithmetic conservation and a transitive-model construction. The direct Reinhardt bound is independent of this additional input.

## Reproduce the checks

Use a local copy of [the pinned predecessor](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) with LF bytes. Set `UP` to that directory. Run from this directory with Python 3.10 or newer and assertions enabled.

```sh
python -B R273/verify.py "$UP"
python -B audit_frames.py "$UP" R273
```

Compare [primary output](R273/replay.txt) and [whole-tape tests](frames.txt). The optional [Lean supplement](supplement/README.md) checks five lemmas about the changed clauses. The [construction](R273/reinhardt273.tex) and [arithmetic supplement](Arithmetic.tex) are paper proofs, with an [inventory of checks and limits](RESEARCH.md). No full Lean verification, independent peer review or minimality claim is made.

This AI-assisted work adapts [maxilism's R287](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The reduction, equivalent gates, decoder, checks and proof supplements are new here. See [attribution and provenance](R273/PROOF.md).
