# Ordinary consistency and the 182-state NF + full AxCount machine

The [final paper](AxCount182-SEFA.pdf) gives the subsequent marked-chart, native interpretation and enumeration arguments. The conditional statement below records the initial audit.

## The claim

Let C be NF with full Rosser Counting. Use its internal Frege natural numbers, with the singleton type-raising map fixing every such number. Fix a usual effective proof predicate for C, binary blank-tape step-count BB, and an arithmetical formula E(k) asserting BB(182) equals the numeral for k. The target is a single SEFA statement

    Con(C) ↔ ¬∃k,p Proof_C(p, code(E(k))).

Uniformity includes the formation of the closed instance as k varies inside SEFA. No assertion of arithmetic soundness occurs.

## What suffices

Let H mean that the literal machine eventually halts. Two distinct transfers suffice.

* A fixed C-proof of ¬Con(C) → H, with H and the proof predicate expressed in the same interpreted arithmetic used for E. Its verification is a finite computation in SEFA. This does not require that SEFA prove totality of the whole proof search.
* SEFA proves that a halting trace yields existence of a C-proof of contradiction. A uniform extraction with SEFA-provably total bound is one way to obtain this. A proof wholly in C of this direction would not by itself suffice.

In addition one needs uniform syntactic simulation in C of finite runs, elementary proof manipulation, and SEFA's formalized second incompleteness implication for this C-predicate. For the latter it suffices to interpret elementary arithmetic with a verified proof translation and verify the Hilbert–Bernays derivability operations for the chosen presentation. A presentation using stratified comprehension must include an effective axiom check (or include witnesses of stratification in proof certificates). Identify the interpreted exponentiation, syntax, proof substitution, and machine conventions with the actual formula selected for E. An abstract model comparison does not specify that identification.

## Conditional theorem and proof

Assume these transfers and syntactic conditions. In SEFA suppose Con(C) and let p prove E(k). Simulate the machine for k steps. The space-time tableau has O((k+1)^2) entries since a head moves at most one cell per step. A halt gives a C-refutation by the second transfer. Otherwise produce a C-proof of no halt up to k by instantiating the concrete transition equations on this tableau. Under an elementary arithmetic simulation with binary coding, the tableau, the proof transcript, and instantiation of the fixed local checks have elementary bounds in k. Choose a consistent convention for the final transition and include it in the check at k. Append p and the theorem instantiating the BB upper bound on this named 182-state table. This gives a C-proof of ¬H. Compose it with the first transfer inside C to obtain a C-proof of Con(C), contradicting formalized second incompleteness. Conversely, from any C-refutation produce by explosion a proof of E(0). This direction is independent of the machine.

## Calibration audit

Gutin and Glazer, 25 November 2026, specify 182 working states, 364 rows, blank two-way tape and start k:74. The authenticated table has SHA-256 d99fe0163acc608b1bed679e9c72a941bd05d37c285e6db0a12cb111eca25e7b. The source has 3,397 instructions. Their replay records 67,998 initial steps, 4,485 phase domains, 16 arithmetic induction results, and the two redirects deleting d:39. These are recorded checks, not a fresh replay here. [Release and identities](../../../upstream/wlad-svennik/notes/nf-axcount-bb182/README.md)

The release traces absence of a numerical goal proof through a quotient, Boolean basis and tester, readback and a proper range injection to consistency of C. Its counting endpoint concerns all internal naturals. In the opposite direction a counted function model needs a special full chart with TT=F and FT=B, the native B law and unconditional readback. The inherited chart is a written argument. Neither the mutual interpretations alone nor the arithmetic kernel jobs verify this chart. Physical halting corresponds to a numerical goal proof using row soundness and reachability, finite proof words, and marker synchronization for the enumeration starting at 1. These too include written components. [Calibration audit, sections “The two directions” and “Changing the blank start”](../../../upstream/wlad-svennik/notes/nf-axcount-bb182/Calibration_Audit.txt)

Even accepting both manuscript directions as ordinary mathematics leaves two proof-theoretic questions. First, can C itself carry out the quotient/model and cofinal-enumeration reasoning from a C-refutation to H, or can a syntactic translation replace it? Second, can SEFA turn an actual finite run through the numerical proof system and full chart into a C-refutation? For the latter one could interpret each finite numerical deduction in C and certify the translation cost. Existence of a suitable structure or a consistency implication in a stronger background does not supply that weak proof. The inspected release documents furnish neither the fixed C-proof nor a SEFA verification of this extraction. The conditional theorem does not certify the target equivalence for the literal table.

## Z and ZC

For U equal to the specified presentation of Z or ZC, a SEFA-verified map of U-proofs of each numerical E(k) to C-proofs of that same instance transfers the obstruction under Con(C). A model construction for another theory needs a separate arithmetic-absoluteness or proof-translation argument. Check the interpretation for Choice before applying it to ZC, since NF itself refutes universal Choice. An interpretation may satisfy Choice on its interpreted domain. Even a correct translation U→C gives Con(C)→Con(U), the opposite implication from the one needed to substitute Con(U) into this conditional result. The ordinary-Con(U) equivalence at 182 would require an additional argument. A direct 1,480-state Z machine addresses a different index and uses its own calibration.
# Native arithmetic without a primitive pair

Use internal Frege finite cardinals. Let τ denote the NF singleton type shift on cardinals, and use ordinary Kuratowski pairs. Addition of k and n uses disjoint finite representatives. For fixed finite A of size k, induction on n produces a disjoint set D of size n: A∪D is finite by finite-set induction, so Infinity supplies a fresh element to extend D. Disjoint unions give the addition successor equation and ordinary bijections give uniqueness.

For k=|A|, n=|D| define product p by τ²(p)=|A×D| with Kuratowski pairs. This relation has k,n,p at the same type. Begin with p=0. Extending D by a fresh point d adds the disjoint fiber A×{d}, whose cardinal is τ²(k) by the homogeneous bijection {{a}} ↔ ⟨a,d⟩. Singleton lifting preserves disjoint sums. Hence p+k witnesses the next product, and injectivity of τ² gives uniqueness. Representative changes lift to bijections of products. Arithmetic formulas using these homogeneous relations admit stratified comprehension, giving induction by the Frege definition of the finite cardinals. The successor existence and injectivity axioms follow by adjoining a fresh point and finite cancellation. This supplies the usual interpretation of PA in NFU+Infinity, hence also in pure NF and its full-counting extension once Infinity is available. All later proof predicates, machine codes and finite simulations use PA formulas under this interpretation. This removes a possible extra pairing assumption from the argument. [C₀ primary report, §8.1 items 1–4](https://github.com/wlad-svennik/notes/releases/download/c0-198-2026-11-11/C0_198_proofs_2026-11-11.pdf)
