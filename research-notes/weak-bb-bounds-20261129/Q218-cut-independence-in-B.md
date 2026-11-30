# Q218 and numerical independence over bounded arithmetic

Let B be IΔ₀ + Ω₁ with the project's ordinary shared-line first-order proof predicate, and H the existence of a complete first-halting rectangle for the original binary Q218 table on blank tape. Write □ for ordinary B-provability. This paper deduction received an independent source review. The [review record](AUDIT.md) lists the checks.

## Machine input

Let J be the fixed cut J₃₅. B proves that J is initial, contains zero and is closed under the operations of the bounded arithmetic presentation, including smash. The accepted cut-local compiler takes any ordinary Q-refutation in J to a literal halt. Its final advertised predicate uses a square-pair sequence. For the rectangle use the construction *before* square-pair packing. Sections 3–4 of the source produce all the consecutive dense configurations with a blank start and terminal 218. The head offsets follow by a bounded scan of the moves. On a run of length t all visited positions lie in [−t,t]; the quadratic-size array of tape bits is obtained by replaying the writes. The construction explicitly funds the list of t+1 configurations, so a fixed polynomial in t bits is available by smash. Bounded induction checks agreement of the head-relative stacks and the rectangle after each move. No general conversion from an arbitrary compressed history is used.

Write ΔA for ∃p(J(p) ∧ Prf_B(p,⌜A⌝)). In B, a B-refutation in J produces a Q-refutation in J. Relativize the fixed ordinary consistency comparison Con(Q) → Con(B) to the B-model J and take the contrapositive there. The ordinary syntactic checks on supplied proofs are absolute on this cut: their scans use polynomially many bits and J is initial and smash-closed. Composing with cut-local compilation gives a fixed B proof of Δ⊥ → H.

## Uniform proof quotation

For each fixed sentence A, B verifies the following operation on a supplied proof p of A. Print a B proof of Prf_B(t_p,⌜A⌝), where t_p is a linear-length binary-valued term for p. The explicit first-order checker uses deterministic polynomial-length parse and inference checks. Record its successful computation and specialize its fixed verification lemmas, with compact terms for the checked pieces. Also print a B proof of J(t_p). Start from J(0) and append one instance of closure under x ↦ 2x+b per input bit b, most significant first. Use a term 2·s+b containing just one copy of s. Each added line has polynomial length, and previous proof lines are referenced. Conjoin these results and introduce the existential to obtain a proof of ΔA.

This operation has a fixed polynomial bound on output bits and workspace in |p|+1. Fixed iterations of smash fund the construction; bounded induction verifies the strings, bit-prefix terms, successful checks and proof-line references. This last induction concerns proof *syntax*, including for the lines about J. It never uses induction on the truth of J. Thus B proves □A → □ΔA. When p itself is in J, the new proof code also lies in J by its size bound. No assertion of membership in J for every p is needed.

## Diagonal argument

Fix G with B ⊢ G ↔ ¬ΔG. For any p proving G, take the quotation proof of ΔG just described. Independently append the fixed implication G → ¬ΔG to p. Combine these two derivations by ordinary contradiction. Call the resulting refutation r. The construction still has polynomial bit length, and B verifies it for all supplied p, including nonstandard p. It follows that

- B ⊢ □G → □⊥,
- B ⊢ ΔG → Δ⊥, since p in J implies r in J.

If ¬H, the machine input gives ¬Δ⊥, then the second implication gives ¬ΔG, and the fixed point gives G. Thus B ⊢ ¬H → G. Append this fixed deduction to any purported B proof of ¬H and apply the first implication. This gives B ⊢ □¬H → □⊥. Consequently B+Con(B) proves ¬□¬H. The converse consistency implication follows by explosion.

There is a second check on the use of the cut. Relativize the fixed theorem □G → □⊥ to J. The codes of G and ⊥ occur as closed constants in the proof checks. Absoluteness of these checks gives precisely ΔG → Δ⊥. For the ordinary proof quotation used above, see [Buss, §§2.1.1–2.1.2](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=38).

## From a halt to an ordinary B refutation

The [flat extraction](../q183-20261127/FLAT-EXTRACTION.md) converts a supplied Q218 rectangle to a native proof packet in B. Interpret its membership atom by the all-natural-number relation in the [nine-head audit](../q218-review-20261127/REVIEW.md). Use the nine fixed axiom derivations, the two exceptional atom codes, modus ponens, generalization and the selected contradiction root from the [ordinary proof translation](../q218-review-20261127/DIRECT-B-REVERSE-REPAIR.md). That document states its theorem for a modified formula decoder with an extra head. For the original table only the common nine heads are used. In the historical decoder each positive child has at most half the bit length of its parent. Thus a binary formula tree decoded from a field of bit length L has depth at most 1 + floor(log₂ L) and O(L+1) nodes, with zero terminal. Binary search inverts the Cantor pair in polynomial time. Explicit formulas and proof-line references therefore fit in polynomially many bits of the supplied packet. B can verify the interpretation line by line and produce an ordinary refutation, using the fixed original-language interpretation proofs or the [ordinary presentation comparison](../../machines/b-bb100000-20261127/B-ORDINARY-PRESENTATIONS.md). This proves B ⊢ H → □⊥.

## Numerical consequence

Use the conventional full-history step-count predicate and the project's literal unary output numeral. For a proof p ending in BB(218)=n, n≤|p|. Simulate up to n moves and build the polynomial-bit prefix in B using p for capacity. Work in B+Con(B), which proves ¬H by the ordinary flat extraction and soundness direction. The simulation therefore supplies a surviving prefix. A B proof of that finite fact can be printed uniformly, checking the explicit rows and applying the fixed determinism lemma to rule out any halt by n. The upper-bound conjunct of p then gives a B proof of ¬H, already excluded. Thus B+Con(B) rules out all such proofs, uniformly in p and the output numeral. Equivalently B proves Con(B) iff there is no B proof of any such numeral value. The converse follows by explosion at zero. The same proof handles a numeral upper bound alone. This syntax quantifies over supplied proofs with a recognizable literal numeral; it does not assume that the code of a unary numeral exists for every number in B. The bound n≤|p| would require a separate replacement if outputs were compact binary terms.

## Sources

- [Cut-local compiler review receipt](https://github.com/elliotglazer/busy-beaver/blob/501a3140fbd047bcb6fca2fc0bdf91b1f7eaa372/research-notes/k215-optimization/review/q218-j35-blank-cut-accepted-20261119.json)
- [Original blank-cut construction, sections 3–4 and 8–9](https://github.com/elliotglazer/busy-beaver/blob/501a3140fbd047bcb6fca2fc0bdf91b1f7eaa372/research-notes/k215-optimization/lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage/fulltr-growth-audit/blank-cut-composition/blank-cut-composition-v2.txt)
- [Rectangular history extraction](https://github.com/elliotglazer/busy-beaver/blob/501a3140fbd047bcb6fca2fc0bdf91b1f7eaa372/research-notes/q183-20261127/FLAT-EXTRACTION.md) and [original nine-head calculus review](https://github.com/elliotglazer/busy-beaver/blob/501a3140fbd047bcb6fca2fc0bdf91b1f7eaa372/research-notes/q218-review-20261127/REVIEW.md)
- [Buss, First-Order Proof Theory of Arithmetic, §4.3.1](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf)
- [Project proof conventions](https://github.com/elliotglazer/busy-beaver/blob/501a3140fbd047bcb6fca2fc0bdf91b1f7eaa372/machines/b-bb100000-20261127/B-ORDINARY-PRESENTATIONS.md)
- [Exact upper-bound formula and full rectangular histories](../sefa-bb-determination-20261127/q/b-bb100000-20261127/EXPLICIT-EVENT-UPPER.md). Use its fixed-state construction at 218 (or at 217 after folding).
