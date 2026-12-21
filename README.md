# Busy Beaver constructions and research evidence

This repository archives binary Turing machines, their proof arguments and the files needed to reproduce the implementation checks. State counts use working states and a separate halt state.

## December 21 · PRA144

The [144-state machine](research-notes/pra144-20261221/machine.tm) merges two decoder states by reading adjacent tape bits. The [paper](research-notes/pra144-20261221/PRA144.pdf) transfers the equivalence with ordinary PRA consistency and the four numerical bounds. [Two independent checks](research-notes/pra144-20261221/README.md) verify all three exceptional transitions.

## December 21 · PRA145

The [145-state machine](research-notes/pra145-20261221/machine.tm) changes two numerical rules and their order. The [paper](research-notes/pra145-20261221/PRA145.pdf) proves the equivalence with ordinary PRA consistency in EFA and the numerical exclusion for PRA, $I\Sigma_1$, $\mathsf{RCA}_0$ and $\mathsf{WKL}_0$, each with its own consistency assumption. The [evidence](research-notes/pra145-20261221/README.md) includes independent checks and the intermediate 146-state table.

## December 21 · A 149-symbol ZF program

The new [ZF machine](research-notes/zf-short-reader-20261221/machine.tm) ties R. Gutin’s 145-state bound. A [shorter storage rule](research-notes/zf-short-reader-20261221/TwoReads.pdf) replaces one nested read with the input itself. The [independent checks](research-notes/zf-short-reader-20261221/README.md) explain why shortening the program by 16 symbols preserved the state count.

## December 21 · SEFA178

The [178-state SEFA machine](research-notes/sefa178-20261221/machine.tm) merges two decoder states and reroutes two callers. The [paper](research-notes/sefa178-20261221/SEFA178.pdf) proves the numerical exclusion in EFA + Con(SEFA) for every size from 178 on. The [independent replay](research-notes/sefa178-20261221/README.md) accounts for the extra 1,988 startup moves and checks every phase against the preceding table.

## December 21 · SEFA179

The [179-state SEFA machine](research-notes/sefa179-20261221/machine.tm) shares a comparison state with the decoder while keeping all thirteen numerical rules of the 181-state search. The [paper](research-notes/sefa179-20261221/SEFA179.pdf) proves the numerical exclusion in EFA + Con(SEFA) for all sizes from 179 on. The [release](research-notes/sefa179-20261221/README.md) includes both finite checks and the independent audit.

## December 21 · SEFA180 and Z191

The new [180-state SEFA table](research-notes/joint-routing-20261221/SEFA180.tm) and [191-state Zermelo table](research-notes/joint-routing-20261221/Z191.tm) shorten the 181- and 194-state searches while preserving their numerical rules. The [paper](research-notes/joint-routing-20261221/JointRouting.pdf) gives the direct numerical exclusions in EFA plus ordinary consistency of the respective theory. The [release](research-notes/joint-routing-20261221/README.md) contains the programs, signed layouts, finite checks and audit notes.

## December 21 · Five machines and six numerical bounds

| Theory | States | Paper proof in EFA plus the indicated theory’s consistency |
| --- | ---: | --- |
| PA | 140 | [Arithmetic and the separating congruence](research-notes/fusion-audits-20261221/PA140.pdf) |
| Z₂ | 141 | [Full second-order arithmetic](research-notes/fusion-audits-20261221/Z2_141.pdf) |
| NF + Cantorian Sets | 143 | [The seven-row calculus](research-notes/fusion-audits-20261221/NFCS143.pdf) |
| ZFC with every finite Mahlo order as a scheme | 143 | [The finite-rank reduction](research-notes/fusion-audits-20261221/FiniteMahlo143.pdf) |
| ZF / ZFC / predicative NBG | 145 | [Two reads and the graph model](research-notes/fusion-audits-20261221/ZF145.pdf) |
| IΣ₁ + LT | 162 | [The Laver-table proof search](research-notes/fusion-audits-20261221/LT162.pdf) |

The [shared controller proof](research-notes/fusion-audits-20261221/FusionController.pdf) supplies the machine step for PA, Z₂ and ZF. The [audit index](research-notes/fusion-audits-20261221/README.md) links R. Gutin’s original machines, the separate consistency assumptions for conditional transfers, all LaTeX sources and the finite checks. The weak-arithmetic arguments are paper proofs.

## December 20 · Four shorter proof searches

Each row gives a direct bound verified by a paper argument in EFA plus the ordinary consistency of the indicated theory. For the PRA group the consistency assumption is taken separately for each theory.

| Theory | Previous | Working states | Proof |
| --- | ---: | ---: | --- |
| ZF + a Reinhardt cardinal | 229 | [225](research-notes/records-20261220/R225/machine.tbl) | [Decoder comparison and conditional transfers](research-notes/records-20261220/R225/transfer.pdf) |
| Zermelo set theory | 212 | [194](research-notes/records-20261220/Z194/machine.tm) | [Products and pointed graphs](research-notes/records-20261220/Z194/Z194.pdf) |
| PRA / IΣ₁ / RCA₀ / WKL₀ | 166 | [147](research-notes/records-20261220/PRA147/machine.tm) | [Primitive recursive arithmetic](research-notes/records-20261220/PRA147/PRA147.pdf) |
| Superexponential arithmetic | 297 | [181](research-notes/records-20261220/SEFA181/machine.tm) | [Scaled doubling](research-notes/records-20261220/SEFA181/Scaled.pdf) |

The [release notes and evidence](research-notes/records-20261220/README.md) include proof sources, reproduction commands and finite implementation checks. For ZFC + I0 and ZFC + I3 the 225 bound additionally follows assuming Con(ZFR), as explained in Section 4 of the Reinhardt paper.

## December 20 · Finite and uniform reflection

The [two arithmetic constructions](research-notes/relative-recursion-20261220/README.md) study the effect of adding a recursion to the numerical proof search. The [158-state machine](research-notes/relative-recursion-20261220/Jump158/machine.tm) treats the union of the finite iterations of 1-consistency over IΣ₁. The [171-state machine](research-notes/relative-recursion-20261220/Tri171/machine.tm) treats one further reflection step over that union. Both numerical bounds use EFA plus the corresponding consistency assumption. For 171 the full consistency equivalence in the ordinary arithmetic language needs a stronger metatheory.

## December 19 · Unbounded Laver periods in 164 states

Let T be IΣ₁ + LT, where LT asserts that the first-row periods of the classical Laver tables are unbounded. The [164-state machine](research-notes/lt164-20261219/machine.tm) gives a [paper proof](research-notes/lt164-20261219/LT164.pdf) in EFA plus Con(T) that T cannot prove any numerical upper bound for BB(n) when n ≥ 164. Section 8 gives the conditional transfers to ZFC with a huge cardinal, a Woodin cardinal, zero sharp, a subtle cardinal or a weakly compact cardinal. The [release](research-notes/lt164-20261219/README.md) includes the source, research notes, companion proofs and replay archive.

## December 17 · A Reinhardt cardinal in 229 states

The [229-state table](research-notes/reinhardt229-20261217/machine.tbl) lowers the direct bound for choiceless ZF with a Reinhardt cardinal from 273. The [paper](research-notes/reinhardt229-20261217/reinhardt229.pdf) proves in EFA plus Con(ZFR) that ZFR cannot prove any numerical upper bound for BB(n) when n ≥ 229. Section 11 gives the seven conditional transfers under that same assumption. The [release](research-notes/reinhardt229-20261217/README.md) includes the proof source, decoder checks and mathematical handoff.

## December 17 · A limit club Berkeley cardinal in 326 states

For ZF with a limit club Berkeley cardinal, the [326-state machine](research-notes/lcb326-20261217/machine.tbl) lowers the direct bound from 511. The [paper](research-notes/lcb326-20261217/LCB326.pdf) proves the numerical bound in EFA with the consistency of the stated theory. The [replay package](research-notes/lcb326-20261217/README.md) reconstructs the table and checks all four emitted formulas.

## December 17 · BB(5) in bounded arithmetic

[The hard cases of BB(5) in bounded arithmetic](research-notes/bb5-bounded-20261217/bb5-bounded.pdf) studies the induction needed for the hardest nonhalting cases. The [source and replay files](research-notes/bb5-bounded-20261217/README.md) include a four-stage check of Skelet #17. A full derivation in B or EFA remains open here.

## December 17 · A Reinhardt cardinal in 273 states

For choiceless ZF with a Reinhardt cardinal, the [273-state machine](research-notes/reinhardt273-20261217/R273/machine.tbl) lowers the direct bound from 285. The [paper and verification files](research-notes/reinhardt273-20261217/README.md) include the EFA argument and seven conditional bounds under the same Reinhardt consistency assumption.

## December 12 records

The [new proof index](research-notes/New-records-20261212.md) links the machines, paper arguments and executable checks. See also the [first release of the day](research-notes/December-12-bounds.md) for the 147-state and 172-state predecessors.

| Theory | Working states | Paper proof |
|---|---:|---|
| ZF + a limit club Berkeley cardinal | [511](research-notes/lcb511-20261212/machine.tm) | [Proof and replay](research-notes/lcb511-20261212/README.md) |
| ZF + a Berkeley cardinal | [450](research-notes/six-20261212/Berkeley450/machine.tm) | [Proof and replay](research-notes/six-20261212/Berkeley450/README.md) |
| ZF + DC + a Reinhardt cardinal | [333](research-notes/reinhardt-dc333-20261212/machine.tbl) | [Proof and replay](research-notes/reinhardt-dc333-20261212/PROOF.md) |
| ZF + a Reinhardt cardinal | [285](research-notes/six-20261212/Reinhardt285/machine.tbl) | [Proof and replay](research-notes/six-20261212/Reinhardt285/PROOF.md) |
| ZFC + $I_0$ | [468](research-notes/i0-468-20261212/I0-468.tm) | [Proof and replay](research-notes/i0-468-20261212/PROOF.md) |
| ZFC + $I_3$ | [275](research-notes/six-20261212/I3-275/machine.tm) | [Proof and replay](research-notes/six-20261212/I3-275/PROOF.md) |
| ZFC + a huge cardinal | [371](research-notes/huge371-20261212/replay-shared-candidate.tm) | [Proof and replay](research-notes/huge371-20261212/README.md) |
| ZFC + a Woodin cardinal | [421](research-notes/woodin421-20261212/replay-shared-candidate.tm) | [Proof and replay](research-notes/woodin421-20261212/README.md) |
| ZFC + $0^{\#}$ | [337](research-notes/zero-sharp337-20261212/machine.tbl) | [Proof and replay](research-notes/zero-sharp337-20261212/PROOF.md) |
| ZFC + a subtle cardinal | [309](research-notes/subtle309-20261212/replay-shared-candidate.tm) | [Axiom and decoder](research-notes/subtle309-20261212/README.md) |
| ZFC + a weakly compact cardinal | [351](research-notes/weak351-20261212/machine.tm) | [Proof and replay](research-notes/weak351-20261212/README.md) |
| NF + CS / ZFC with the finite Mahlo scheme | [180](research-notes/six-20261212/CS180/machine.tm) | [Proof and replay](research-notes/six-20261212/CS180/proof.md) |
| ZFC + a Mahlo cardinal | [348](research-notes/mahlo348-20261212/machine.tm) | [Proof and replay](research-notes/mahlo348-20261212/README.md) |
| NF + AxCount | [169](research-notes/six-20261212/AxCount169/machine.tm) | [Proof and replay](research-notes/six-20261212/AxCount169/proof.md) · [Numerical argument](research-notes/six-20261212/AxCount169/LOGIC.md) |
| Zermelo set theory | [212](research-notes/six-20261212/Z212/Z212.tm) | [Proof and replay](research-notes/six-20261212/Z212/README.md) |
| Second-order arithmetic $Z_2$ | [242](research-notes/z2-242-20261212/g27-l58000283-242.tm) | [Proof and replay](research-notes/z2-242-20261212/README.md) |
| KP with Infinity | [338](research-notes/kp338-20261212/machine.tm) | [Proof and replay](research-notes/kp338-20261212/README.md) |
| PRA / $I\Sigma_1$ / $\mathrm{RCA}_0$ / $\mathrm{WKL}_0$ | [166](research-notes/pra166-20261212/machine.tm) | [PRA construction and transfers](research-notes/pra166-20261212/proof.md) |
| SEFA | [297](research-notes/sefa297-20261212/machine.tm) | [Proof and replay](research-notes/sefa297-20261212/README.md) |
| EFA | [146](research-notes/pointed-adjunction-20261212/efa/round-efa/release146/machine.tm) | [Ordinary numeral bounds](research-notes/pointed-adjunction-20261212/efa/round-efa/release146/PROOF.md) |
| $B=I\Delta_0+\Omega_1$ | [146](research-notes/pointed-adjunction-20261212/efa/round-efa/release146/machine.tm) | [Bounded arithmetic proof](research-notes/pointed-adjunction-20261212/b/round-B147/Transfer146.md) |

The [six latest reductions](research-notes/six-20261212/README.md) bring the total to 21 improved rows out of 24. The [audit](research-notes/six-20261212/AUDIT.md) and [replay instructions](research-notes/six-20261212/INPUTS.md) cover all six. The ordinary Zermelo bound is 212. The [conditional bound of 169](research-notes/six-20261212/AxCount169/LOGIC.md#numerical-consequence) assumes consistency of NF + AxCount.

The [full 24-row search report](research-notes/Search-20261212.md) includes the unchanged bounds, rejected variants and a faster startup for the 159-state ZF machine.

The two 146 entries use the same table. EFA proves nonhalting equivalent to ordinary $\mathrm{Con}(Q)$. In B the implication from nonhalting to $\mathrm{Con}(Q)$ is unprovable, but a restriction to a definable cut suffices for the numerical result.

The [ordinary BB proof index](research-notes/ordinary-bounds-12674.md) gives the EFA + Con(T) arguments for all 23 rows from EFA upward in wiki revision 12674. It separates the results using each theory's own consistency from the conditional improvements and links the [table checks](research-notes/ordinary-tables-12674.md).

## December 10 constructions

Each proposal gives a blank-tape machine and a paper argument that, assuming the theory is consistent, it cannot prove any particular numeral upper bound on BB(n) for each fixed n at or above the listed size. The move into halt counts.

| Theory | Working states | Argument |
|---|---:|---|
| Pure New Foundations | [132](research-notes/nf132-20261210/machine.tm) | [NF proof search and review questions](research-notes/nf132-20261210/REVIEW.md) |
| First-order ZF with Foundation | [159](research-notes/zf159-20261210/machine.tm) | [Construction](research-notes/zf159-20261210/DRAFT.md) and [comparison with ordinary ZF proofs](research-notes/zf159-20261210/IMPORTS.md) |
| Peano arithmetic | [141](research-notes/pa141-20261210/machine141.tm) | [Direct proof search](research-notes/pa141-20261210/DIRECT.md) and [proposed equivalence in PRA between halting and a PA refutation](research-notes/pa141-20261210/REVIEW.md) |

The [132-state PA argument](research-notes/nf132-20261210/PA-COROLLARY.md) uses the NF machine. Alongside Con(PA), it invokes the Holmes–Wilshaw model theorem for pure NF or assumes Con(NF) separately. The direct 141-state construction uses PA proofs alone.

The [December 11 paper audit](research-notes/December-11-bounds.md) derives the numerical bounds in EFA plus each theory’s ordinary consistency. It includes the [missing PA141 gate argument](research-notes/PA141-probes.md) and explains the manuscript dependencies of the Mac, BZ and BZC transfer.

Run `python -B check_all.py` with Python 3.11 or later in each package ([NF132](research-notes/nf132-20261210/), [ZF159](research-notes/zf159-20261210/), [PA141](research-notes/pa141-20261210/)). The checks cover file hashes, blank-tape configurations and finite program tests. The unbounded simulations and proof translations are paper arguments.

## Numerical Busy Beaver bounds in weak arithmetic

FireflySentinel’s **ZF187** lowers the ZF / ZFC / NBG bound to 187. The Lean proof covers the literal machine and ZF. The paper derives the numerical bound for each theory in EFA with its ordinary consistency assumption. [Paper proof (PDF)](machines/zf187-firefly/paper.pdf) · [Machine and audit](machines/zf187-firefly/README.md) · [Earlier ZF191 proof](machines/zf191-firefly/paper.md)

For choiceless ZF with a Reinhardt embedding and full expanded Separation and Collection, EFA + Con(ZFR) rules out every ZFR proof assigning a numeral to **BB(325)**. EFA proves that the 325-state machine halts exactly when ZFR has an ordinary refutation. [R325 paper, table and independent audits](machines/reinhardt325/README.md) · [Earlier R332 construction](machines/reinhardt332/README.md)

For classical Kripke–Platek set theory with Infinity, EFA + Con(KP) rules out every KP proof of a numerical value for **BB(350)**. The [KP350 release](machines/kp350/README.md) contains the binary transition table, a paper proof, an independent review, and the compiler replay. The [KP987 release](research-notes/kp-optimization-20261129/README.md) records the earlier 33-rule construction.

For every theory T in the updated Logical Independence table, EFA + Con(T) suffices for the listed numerical bound under the stated numeral and arithmetic conventions. The new I0-specific construction gives 491 states. Chang's 451-state Berkeley search supplies the Berkeley row. [Theory-by-theory sources](research-notes/efa-row-bounds-20261129/README.md) · [I0 machine and paper proof](research-notes/efa-row-bounds-20261129/I0-491.md)

EFA + Con(EFA) rules out every EFA proof of an exact value for BB(187). For B = IΔ₀ + Ω₁, B + Con(B) rules out every B proof assigning a literal successor numeral to BB(217), and likewise to BB(218). These are paper proofs for the blank-tape step count. The [proofs, independent audit and 217-state table](research-notes/weak-bb-bounds-20261129/README.md) give the history and numeral conventions.

## November 28 research update

The [NF arithmetic conservation appendix](research-notes/nf-arithmetic-conservation/appendix.pdf) derives agreement of NF, BZ and Mac on first-order arithmetic from the manuscript's finite-height construction. The [review record](research-notes/nf-arithmetic-conservation/AUDIT.md) covers the use of internally finite supports in nonstandard ground models.

| Construction | Previous public count | New working states | What was checked |
|---|---:|---:|---|
| [Zermelo set theory](research-notes/sat-z-update-20261128/README.md) | 222 | **219** | The 219-state table and two intermediate 220-state tables passed 9,682 execution windows each. |
| [Second-order arithmetic](research-notes/sat-z2-update-20261128/README.md) | 360 | **245** | The compiler replayed 9,234 windows and a 104-node native derivation. |
| [SEFA](research-notes/sat-sefa-update-20261128/README.md) | 322 | **308** | The source audit, blank startup, 8,804 symbolic cases and their execution-time bounds reproduced. |
| [PA](research-notes/sat-pa-update-20261128/README.md) | 184 | **184** | Ten transition edits shortened startup by 26 steps. The table passed all 6,776 boundary cases. |
| [NF](research-notes/sat-nf-update-20261128/README.md) | 173 | **173** | Six edits shortened startup by 114 steps. The table passed all 3,932 symbolic phase checks. |

These tables inherit their respective source programs' mathematical arguments. Each linked package states the scope of the executable checks and gives reproduction instructions.

The [pointed-adjunction construction](research-notes/pointed-adjunction-20261128/README.md) fits in **187 working states**, down from 191. Both tables run the same six-head proof search. EFA proves that an ordinary Q refutation would make the new machine halt and that a halt would yield an ordinary EFA refutation. Whether EFA proves that a halt yields an ordinary Q refutation remains open. The [other Q and set-theory experiments](research-notes/q-calculus-update-20261128/README.md) include two 216-state complemented-adjunction tables and a 510-state six-law set-theory table.

The [191-state independence paper](research-notes/bb191-independence-20261128/README.md) gives a proof in SEFA that neither EFA nor B proves an exact value for BB(191) or BB(199). The new implementation transfers the same argument to **BB(187)**. The earlier [conditional PA184 argument](research-notes/bb199-update-20261128/conditional-bound.md) used Con(PA).

The [Q75239 paper](research-notes/sefa-bb-determination-20261127/q/Q75239.pdf) proves the segmented-history result in IΔ₀ + Ω₁. The [EFA1732 paper](research-notes/sefa-bb-determination-20261127/efa/EFA1732.pdf) proves both the full-history calibration and the numerical determination result in EFA. [Protocol A release record](research-notes/sefa-bb-determination-20261127/RELEASE.md).

The [1,413-state KP candidate](research-notes/kp-fused-20261128/TRANSFER.md) implements the same 48 rules as KP1677. Its verification includes both decoded rule streams and the binary startup trace.

The [KP and second-order arithmetic schemas](research-notes/kp-z2-hulls-20261128/README.md) include a direct KP presentation, a cumulative hull interpreted in constructible sets, and a numerical schema equivalent over RCA_0 to full comprehension. The separate one-relation Z2 construction gives a [360-state candidate](research-notes/z2-native-k-20261128/README.md) with a paper calibration and literal replay.

The [222-state Zermelo candidate](research-notes/z-native-k-20261128/README.md) restricts the witnesses that trigger Chang's K hull. Its 224-state companion retains 135 of the 141 native gate operations. Both include ordinary consistency arguments, literal tables and replayable transition certificates.

The [265-state Zermelo candidate and 272-state direct-Infinity variant](research-notes/z-power-fold-20261127/README.md) fold Extensionality and Infinity into a single power-bounded schema. The checkpoint includes the literal tables, ordinary consistency arguments, cost breakdown and reproducible transition checks.

The [weakened K checkpoint for Zermelo set theory](research-notes/z-diagonal-chang-20261127/README.md) contains the 352-state power-bounded candidate and the 381-state deletion-free diagonal K candidate, with literal tables, paper interpretations and replayable physical checks.

The [compact-schema research checkpoint](research-notes/compact-set-schemata-20261127/README.md) contains rebuilt candidates for Zermelo set theory (1,333 states), KP with Infinity (1,677), and full second-order arithmetic (1,366), with proof translations, generators and independent transition checks.

The [SEFA determination papers](research-notes/sefa-bb-determination-20261127/README.md) give theory-by-theory arguments about which numerical Busy Beaver values each theory can prove, with the machine tables, proof dependencies and review findings.

| Construction | Working states | Evidence and present qualification |
|---|---:|---|
| [NF173](upstream/wlad-svennik/notes/nf-bb173/README.md) | 173 | Portable implementation certificates and written NF calibration. No new end-to-end Lean theorem claimed. |
| [NF+AxCount182](upstream/wlad-svennik/notes/nf-axcount-bb182/README.md) | 182 | Portable implementation certificates; full Rosser AxCount calibration includes written arguments. |
| [PA184](machines/pa184/README.md) | 184 | Protocol A paper proof: PRA proves ordinary Con(PA) iff blank-tape nonhalting. Exact implementation and proof encodings checked; see version 3.0 and its review scope. |
| [ZF192](machines/zf192/README.md) | 192 | Pinned upstream table, program and paper; structural checks reproduced here. No new end-to-end verification claimed by this import. |
| [NF+CS197](upstream/wlad-svennik/notes/nf-cs-bb197/README.md) | 197 | Portable physical evidence; unrestricted Cantorian-to-strongly-Cantorian schema. Calibration uses a specified unpublished NF/NFU manuscript. |
| [C₀198, two variants](upstream/wlad-svennik/notes/c0-198/README.md) | 198 | Exact C₀ construction with consistency bounds; not identified with NF. |
| [Q218](machines/q218/README.md) | 218 | Historical paper result in PRA. Does not meet the current B = IΔ₀ + Ω₁ target; new B-specific objections must accompany old favorable receipts. |
| [PRA241](machines/pra241/RELEASE.md) | 241 | Protocol A paper proof: PRA proves ordinary Con(PRA) iff literal blank-tape nonhalting; six decoder edits and complete quotient independently reviewed. |
| [PRA243](machines/pra243/RELEASE.md) | 243 | Protocol A paper proof: PRA proves ordinary Con(PRA) iff literal blank-tape nonhalting; complete ordinary/equational/Horn comparison and physical witness bounds reviewed. |


## Direct internally calibrated baselines

| Construction | Working states | Internal paper result |
|---|---:|---|
| [Z1480](machines/z1480/README.md) | 1,480 | Ordinary Zermelo consistency with full histories; the new paper bounds give EFA for flat Hilbert codes. |
| [Z1492](machines/z1492/README.md) | 1,492 | Direct Zermelo consistency in PRA, full histories, fused deterministic returns. |
| [Z1613](machines/z1613/README.md) | 1,613 | PRA-internal ordinary Con(Z), full histories, checked quotient of the Z1618 proof checker. |
| [PRA235](machines/pra235/REVIEW-STATUS.md) | 235 | Ordinary PRA consistency, complete author paper and independently reproduced implementation checks. |
| [B / Q75239](research-notes/sefa-bb-determination-20261127/q/README.md) | 75,239 | Ordinary Con(Q) in B with generic segmented certificates and a nine-cell tape invariant. |
| [B / Q75325](machines/q75325/README.md) | 75,325 | B-internal ordinary consistency with segmented certificates, using a seven-cell tape invariant. |
| [B / Q75734](machines/q75734/README.md) | 75,734 | B-internal ordinary Con(B) and Con(Q) with generic segmented halting certificates. |
| [EFA1732](research-notes/sefa-bb-determination-20261127/efa/README.md) | 1,732 | EFA proves ordinary consistency iff full-history nonhalting, and iff EFA proves no particular BB(1732) value. |
| [EFA1734](machines/efa1734/README.md) | 1,734 | EFA-internal ordinary consistency, full blank-tape histories, verified address permutation. |
| [EFA1737](machines/efa1737/README.md) | 1,737 | EFA-internal ordinary consistency, using a predecessor-specific scratch-address invariant. |
| [EFA1764](machines/efa1764/README.md) | 1,764 | EFA-internal ordinary consistency, using a fused address return. |
| [SEFA322](machines/sefa322/README.md) | 322 | Step-preserving quotient of SEFA360. Ordinary EA-plus-superexponentiation comparison by a paper argument. |
| [SEFA360](machines/sefa360/README.md) | 360 | Two additional tower equations, all 8,804 dispatch bounds verified and a full-history proof. |
| [EFA1867](machines/efa1867/README.md) | 1,867 | Ordinary EFA1 consistency and full histories in EFA1. The new quotient of the covered physical machine saves 20 states. |
| [EFA1887](machines/efa1887/RELEASE.md) | 1,887 | EFA1 proves ordinary Con(EFA1) iff full written blank-tape nonhalting; codeword exchange and complete state quotient independently reviewed. |
| [EFA1922](machines/efa1922/RELEASE.md) | 1,922 | EFA1 proves ordinary Con(EFA1) iff literal blank-tape nonhalting; fixed goal initialization record and elementary witness bounds independently reviewed. |
| [EFA1988](machines/efa1988/RELEASE.md) | 1,988 | EFA1 proves ordinary Con(EFA1) iff literal blank-tape nonhalting; unary-distance pool, dense initializer and elementary witness bounds reviewed. |
| [EFA2120](machines/efa2120/RELEASE.md) | 2,120 | EFA1 proves ordinary Con(EFA1) iff literal blank-tape nonhalting; shared pool and elementary witness bounds reviewed. |
| [EFA2779](machines/efa2779/RELEASE.md) | 2,779 | EFA proves ordinary Con(EFA1) iff literal blank-tape nonhalting; unchanged ordinary calculus and a fully covered shared-engine projection. |
| [EFA9840](machines/efa9840/README.md) | 9,840 | EFA proves ordinary Con(EFA1) iff literal blank-tape nonhalting; binary exponentiation, bounded induction and full ordinary proof syntax. |
| [PRA10832](machines/pra10832/README.md) | 10,832 | PRA proves ordinary Con(PRA) iff literal blank-tape nonhalting; Protocol A tracked author verification and independent agent review. |
| [Z1637](releases/z1637-pra-v5.0.md) | 1,637 | PRA proves ordinary Con(Z) iff literal blank-tape nonhalting; pooled implementation, dense initializer and explicit history coding reviewed. |
| [Z1739](machines/z1739/RELEASE.md) | 1,739 | PRA proves ordinary Con(Z) iff literal blank-tape nonhalting; full Separation and Foundation, restored parameter pool and exact physical projection. |
| [Z2364](machines/z2364/README.md) | 2,364 | PRA proves ordinary Con(Z) iff literal blank-tape nonhalting; shared interpreter and universally covered transition projection. |
| [Z9677](machines/z9677/README.md) | 9,677 | PRA proves ordinary Con(Z) iff literal blank-tape nonhalting; Foundation and full Separation, without Choice or Replacement. |

These large baselines establish the requested ordinary-consistency endpoints. They are not competitive state records. The smaller PRA result is [PRA241](releases/pra241-pra-v3.0.md); [PRA243](releases/pra243-pra-v2.0.md) remains archived. The newest EFA and Z releases are [EFA1887](releases/efa1887-efa-v6.0.md) and [Z1637](releases/z1637-pra-v5.0.md). Earlier direct baselines include [EFA2779](releases/efa2779-efa-v2.0.md), [PRA](releases/pra10832-pra-v1.0.md), and [Z2364](releases/z2364-pra-v2.0.md); the [EFA9840 baseline](releases/efa9840-efa-v1.0.md) and [Z9677 baseline](releases/z9677-pra-v1.0.md) remain archived.

The [EFA303 separation](research-notes/efa303-separation-20261127/SEPARATION.md) establishes at reviewed paper level, under standard soundness, that EFA cannot prove the converse from this machine's nonhalting to ordinary EFA consistency. Its forward implication and exact implementation remain as recorded in the [current EFA results](research-notes/EFA-CURRENT-RESULT.md).

## Verification standard

Paper results are being assembled to [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The [version 3.0 release record](releases/pa184-pra-v3.0.md) specifies the PA184 ordinary-consistency result over PRA, its complete TeX/PDF, input bindings, author checks and independent agent review. The [conditional version 1.0](releases/pa184-conditional-v1.0.md) remains historical. Version 3.0 supplies project proofs for its former conditions and the exact arithmetized-predicate comparison. This is a paper result, not a Lean certification.

PRA is acceptable for PA and stronger-theory targets. Q retains its B target. This policy does not automatically lower an existing proof's metatheory. Ordinary syntactic consistency, native-calculus consistency and blank-tape nonhalting are distinct until their connecting arguments are established in the specified base.

Run `node machines/pa184/verify.cjs` for the independent PA184 finite reconstruction and `node evidence/check-tables.cjs` for imported table structures. The latter checks formatting, cardinalities, terminal labels, graph reachability and hashes only. Graph reachability is not blank-tape reachability.

[Import provenance](evidence/import-manifest.json) pins revisions and hashes. [PA184 construction notes](research-notes/pa184/construction/STATUS.md) preserve the original artifacts and explicitly correct their mathematical release scope. Q218 historical records are under `research-notes/q218/historical-review/`; their PRA acceptance must not be read as B acceptance.

The [Q105611 release](releases/q105611-b-sh-v1.0.md) supplies a deterministic binary blank-tape machine for which B proves ordinary Con_Ggamma(Q) iff there is no generic segmented-circuit halting diagram. It has 105,611 working states. This is a reviewed paper theorem with a literal table and reproducible implementation evidence. Segmented diagrams agree with ordinary halting in the standard model, and EFA proves their equivalence with full written histories. The B theorem uses the segmented predicate; it does not establish conventional full-history Busy Beaver independence in B or upgrade the historical Q218 table. The [current Q status](research-notes/Q-CURRENT-RESULT.md) retains the earlier findings and qualifications.

Conversations, credentials and unrelated private material are excluded. Original notices remain with imported material. No blanket license for newly authored research is implied.

[Full saved research manifest](evidence/local-archive-manifest.json) | [Original supplied handoffs](handoffs/README.md) | [Q reproduction commands](research-notes/Q-REPRODUCTION.md).
