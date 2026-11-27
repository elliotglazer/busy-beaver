# Constructive peer review for the Q goal

27 November 2026. Reviewer: q218_review. Target: a fixed blank binary deterministic machine with at most 218 working states, and B = I-Delta0 + Omega1 proving its nonhalting equivalent to ordinary Con_G(Q). These are paper reviews of proposed ingredients. No new machine or state count is certified here.

## A raw flat syntax that preserves the native guards

The first proposal normalized malformed child operands before constructing a formula. That can lose numerical dominance over the original operand, which existing R8 applications use. The repaired proposal keeps the raw child fields.

Set P(0,0)=0. Otherwise encode the binary word 1 gamma(|a|) bin(a) bin(b), where gamma encodes |a|+1 and bin(0) is empty. The four residue tags are I(a,b)=4P(a,b), R(a,b)=4P(a,b)+1, U(x,A)=4P(A,x)+2, and E(a,b)=4P(a,b)+3. Invalid raw codes decode as truth, but constructors do not normalize their children.

The length field determines the first child, and the remaining bits determine the second. Canonical encodings therefore have injective pairing and the asserted partial inverse. Positive pairing dominates both raw operands. I(0,0)=0 and R(0,0)=1 retain the two old aliases. Canonical generated parents strictly exceed positive child labels, which pays the freshness argument using a formula code as a fresh variable label.

For a direct bounded-arithmetic graph put k=|a|, A=2^k, B0=2^|b|, r=|k+1| and R0=2^r. Off (0,0), the proposed arithmetic formula is
P=(R0^2/2+k+1)*A*B0+a*B0+b.
This matches the gamma prefix. All these powers are length upper powers of supplied numbers, respectively bounded by 2(a+1), 2(b+1), and 2(k+1). The safe bound P<16(k+1)^2(a+1)(b+1)<=16(a+1)^3(b+1) is sufficient. Division and remainder check the fields; a bounded scan gives the partial inverse with an invalid flag. Thus the construction has explicit bounded graphs and size bounds rather than depending only on a slogan about polynomial-time totality.

Repeated U(0,A) adds O(log |A|) bits per level, so linear syntax depth need not cost exponentially many bits. The baseline agent reports finite exhaustive codec checks; this review checked the mathematical construction and bounds, not an independent replay of those tests.

## Closed theorem banking and the remaining substitution cost

The Norm/UIRaw/UISchema source layer returns closed theorems. Equality contexts are part of displayed implications, not open proof assumptions. Consequently a global bank can reference a previously proved closed lemma instead of copying its full derivation into each local deduction. K and MP yield H -> P from a closed theorem P when needed. A generalized line is safe when it is a closed theorem; in a genuinely open local deduction, the usual requirement that the generalized variable is not free in the assumption remains necessary.

This sharing does not alone bound the number of recursive helper calls. The archived positive VTA proof gives U_h=2*4^h-1 and A_h=6*4^h-2. Its old quadratic numerical formula coding paid that cost through 2^h<=b. With the proposed flat coding, that argument becomes exponential in syntax depth. This is a defect in reusing that particular bound, not a proof that every compiler must have exponential size.

The exact reviewed sources are the archive files:
- lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt
- lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt
- lanes/integration/pra-proof-translation-technique-review/pra-positive-vta-corollary.txt

## Adding the logical Four head

The proposed extra head is Four(x,A): U(x,A) -> U(x,U(x,A)). It is valid ordinary first-order logic, so adding it does not change the ordinary theory's consistency strength. It is useful because the old Self consumer takes Four as a premise; that consumer is not a guard-free source of Four.

The following acyclic helper organization passes the mathematical dependency review:

1. Vac is structural. Its troublesome same-binder case is exactly Four. A distinct binder uses the child Vac lemma, quantifier lifting and commutation. Atomic and implication cases use the finite vacuity templates.
2. TrF/TrR handles only legal no-capture substitution. At a binder equal to the replaced label, or when the label is absent, stop. Otherwise the binder differs from both the replaced label and the target label, so the equality premise E(y,x) is vacuous for that binder. One recursive call suffices to lift the result.
3. Variable UI for x different from y follows from TrF, Vac for the target in x, and the existing specialization. The x=y case uses Four and Self.
4. Alpha-renaming chooses y absent from all original labels of c. For d=Sub(c,x,y), the forward direction uses UI and GEN_y. Reversing y to x is free-for: the new free y positions arose exactly at original free x positions, hence lie under no inner binder x. The reverse substitution is literally c. The needed vacuity for Q_y d in x follows because d has no free x.
5. Norm can apply these local closed lemmas at each original binder, with polynomial subtree work and earlier-row references.

The exact finite template guards must still be rechecked under the new pair. Numerical dominance and the residue differences R=I+1 and E=I+3 support the old guard equations, but they are not a substitute for evaluating the guard DAG. No physical state price, full compiler bound, or blank-search coverage follows from this review. Symmetry should remain until a separate elimination proof is supplied.

## Axiom-subobject reconstruction

I read q183-20261127/AXIOM-CORPUS-Q218.md. For a supplied ordinary G refutation, prune to live rows. Trace any implication conclusion backwards through its MP major. It is a right-child subobject at each step; GEN cannot conclude an implication, so the chain terminates at an axiom. Thus every MP major, minor and result is an axiom subobject. Every live GEN conclusion reaches an MP-minor use through a finite chain of further GEN steps, because the terminal False is not universal. Hence all live conclusions are axiom subobjects.

For nonvacuous UI, the annotated term occurs literally in the target formula. Its subobjects are therefore already supplied. Vacuous UI may use zero. The NF, NT, Ne, SF and ST auxiliaries descend through existing formula, term and label subobjects; they need no separately generated expanded auxiliary object. This pays the forward supplied-domain Horn derivation.

Frozen one-layer completion builds K, S, Peirce, EF, UI, QK and V heads from the separately supplied formula and label parameters, and adds the 13 fixed equality/Q axioms. Each head has at most three parameters and fixed constructor size, so the cubic domain bound is appropriate. New axiom heads are available to the chart but are not recursively fed back into that phase's parameter enumeration.

This forward argument passes paper review. The reverse implication remains conditional on the archived DAG-UI ordinary proof translation. I did not independently replay the chart implementation, its fixtures, or the whole archived reverse comparison in this review.

## Removing separately generated label parameters

Let S contain every bound or free label occurring in the formula fillers, plus the fixed labels 0 through 3. Keep S fixed and replace all other labels by one z not in S. There is such a z <= |S|. QK and V binders outside S become fresh for their unchanged formula fillers. A UI binder outside S was vacuous; use zero as its term. In nonvacuous UI every term label occurs in the target filler and hence belongs to S. MP and unrestricted theorem GEN commute with this simultaneous structural relabeling. Intermediate formulas can acquire variable identifications without invalidating those rules.

The bound on |S| must count all canonical object nodes, including binary label-path nodes, rather than only root formulas. The constructive agent confirmed that this is the definition of |B_m| and that |B_m|<=m(m+1)+2. The argument then pays the fresh standalone label by a polynomially larger phase. It does not imply that arbitrary formula fillers have short descriptors.

## What coverage remains open

A sufficient condition is that every ordinary refutation p implies the existence of some refutation r whose separate logical-axiom formula fillers all appear in a phase bounded by a fixed polynomial in |p|. The witness r need not be p and no same-skeleton claim is needed. The current work does not prove this condition.

Pooling descriptor outputs can strengthen a single phase. It is not automatically a stronger polynomial coverage class than a universal portfolio. A fixed program with O(log m) advice can run a polynomial chart phase m and output a successful skeleton, provided the exact compiler has a B-provable polynomial simulation bound. Conversely a successful skeleton can supply a finite solution object DAG, subject to checking the exact clause sorts and the ordinary-extraction bound. These are conditional comparisons, not new blank-coverage proofs. The formula-filler extraction comparison has the same condition: the ordinary proof output must have the claimed polynomial bound.

No result in this file turns the original Q218 table into a B-qualified champion, gives a replacement table, or proves all <=218 machines impossible.
