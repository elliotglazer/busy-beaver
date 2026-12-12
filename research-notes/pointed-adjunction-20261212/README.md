# One 147-state machine for EFA and bounded arithmetic

[Binary transition table](efa/release147/machine.tm) · [Construction and replay](efa/release147/README.md) · [Audit](Audit.md) · [Checksums](SHA256SUMS)

Write $E=I\Delta_0+\exp$, $B=I\Delta_0+\Omega_1$, and let $H$ be the existence of a full written first-halting history of this blank binary machine. Q is ordinary Robinson arithmetic. Consistency refers to ordinary first-order proofs with unrestricted cuts.

## What the machine searches for

The [three-scheme calculus](calculus-syntax/proof.md) has two logical schemes and a guarded set-forming operation. Its two special uses let one copy a column and then add a chosen point. This suffices to interpret adjunctive set theory AS, with an empty set and the operation of adjoining a single object, without extensionality. No scheme of stratified comprehension is used.

For the reverse interpretation take AS with the additional sentence $\forall x\ x\notin x$. AS itself interprets that theory. Restrict the domain to irreflexive objects all of whose members are irreflexive. The empty set qualifies, and an adjunction of two such objects has only irreflexive members. It cannot belong to itself. Thus adjunction is preserved on the restricted domain, with the original membership and equality.

Use the [fixed interpretations between AS and Q](https://arxiv.org/pdf/1707.03531#page=50), the [finite target proof](b/finite-U.md), the [modal compilation](calculus-syntax/proof.md) and the [arithmetic bounds on the implementation](b/three-leaf-resources.md). They give

$$
 E\vdash H\ \leftrightarrow\ \neg\mathrm{Con}(Q),
 \qquad B\vdash H\ \longrightarrow\ \neg\mathrm{Con}(Q).
$$

The [older 187-state machine](../pointed-adjunction-20261128/README.md) has the same calibration by its [earlier proof compiler](../bb191-independence-20261128/pa/191-Q-native.md) and [the positive-incidence argument](b/B187.md).

## Two strict limits on the calibration

* In B the converse fails for both [147](b/no-B-converse.md) and [187](arithmetic/Separation-187.md). In a model of EFA with a shortest Q-refutation of nonstandard bit length $n$, restrict to the initial segment of numbers having polynomially many bits in $n$. That segment satisfies B and has the refutation. Any written halt there would yield, in the larger model, a refutation with length polynomial in the bit length of $n$, contradicting minimality. The two schedulers require different size estimates.
* In EFA the nonhalting sentence does not imply ordinary $\mathrm{Con}(E)$ provably. Indeed $E+\mathrm{Con}(I\Delta_0)$ does not prove $\mathrm{Con}(E)$ by Wilkie and Paris, Theorem 8.19 as recorded in [Verbrugge, Remark 2.8.21, p. 39](https://eprints.illc.uva.nl/id/eprint/1960/3/DS-1993-03.text.pdf#page=49). It proves $\mathrm{Con}(Q)$ since $I\Delta_0$ includes Q, hence proves nonhalting. This also explains why a much larger direct EFA-consistency machine serves a different purpose.

## Why both numerical bounds follow

The [EFA proof](efa/release147/PROOF.md) uses the reduction from Q-refutations to halts and the formalized unprovability in EFA of $\mathrm{Con}(Q)$ under the consistency of EFA. The [B proof](b/README.md) restricts that reduction to a definable cut. It is enough to turn any B-proof of nonhalting into a B-refutation.

For each $T$ in $\{B,E\}$ these arguments give

$$
 T+\mathrm{Con}(T)\vdash
 \forall b\ \neg\operatorname{Prov}_T(\ulcorner\mathrm{BB}(147)=\dot b\urcorner).
$$

For literal successor numerals the B argument uses the length of the proof to pay for a simulation. A [second proof](b/Binary-numerals.md) permits binary numerals and, by a [length calculation](calculus-syntax/Binary-audit.md), all explicit closed terms built from $0,S,+,\times$. It uses short proofs of finite Q consistency to avoid the long simulation. The EFA argument also permits ordinary binary numerals. Both exclude upper bounds as well as exact values. The separate question whether $T$ can prove the machine halts is outside these claims.

The evidence consists of paper proofs, a transition patch and finite checks. It includes a [replayable proof certificate](calculus-syntax/README.md) for selected logical derivations. The uniform argument about arbitrary proof codes is written mathematics.
