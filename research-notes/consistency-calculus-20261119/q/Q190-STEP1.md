# First Q190 construction packet

The requested target remains open. No machine in this packet has a proved equivalence in B = IΔ0 + Ω1 between literal blank-start halting and ordinary first-order inconsistency of Q.

The prior Q218 baseline retains its earlier conventional source results. Its weak-base argument uses a cut and does not establish the requested full-universe equivalence. The positive theorem B proves Con(Q) if and only if Con(B) changes the possible theory presentations, but does not construct a literal machine history from an ordinary refutation.

## New complete-source cost probes

Both probes retain the original six logical heads, the full complemented-adjunction formula, the two vacuity guards, and the m8 search driver. They delete the separately emitted symmetry formula. Each source was emitted, optimized by the existing bounded source optimizer, and allocated to a literal binary transition table. The unchanged source regions and all outgoing control-flow edges were checked against the emitter's canonical program.

| Probe | DAG nodes | Instructions | Reachable literal working states | Result |
|---|---:|---:|---:|---|
| Existing Q218 | 199 | 4,702 | 218 | Earlier source results, missing the requested B bridge |
| CADJ without SYM, original point E(v,b) | 193 | 4,511 | 214 | Rejected for the intended ordinary Q interpretation; decidable-model obstruction |
| CADJ without SYM, reversed point E(b,v) | 195 | 4,511 | 215 | Ordinary FOL derives the missing symmetry; native-calculus adapter remains open |

These are complete source programs and measured tables, but neither is an accepted consistency machine. Decoder-prefix checks are not blank-start simulation proofs. The retained engine-row restrictions are synthesis constraints, not a fresh runtime proof. Even the optimistic removal of SYM saves only four states in this backend, so this isolated change cannot meet 190.

The original-orientation source hash is `dab1a0c4c3dede834d1c093a9945d69c08b4b731990f54918ca66525c24fa631`. Its native table hash is recorded in the accompanying receipt. The reversed-orientation source hash is `e134be8886e77c39cc0a58ed826ddcf70aa8b36deeda7f7415393f66e4ff31b3`.

## Exact semantic issue with removing symmetry

Write R(container, member). The existing heads give the following two implications.

1. E(a,b) implies that R(d,a) implies R(d,b).
2. E(a,b) implies that R(a,d) implies R(b,d).

The witness head provides ∀a ∃b E(a,b). The diagonal theorem gives ¬R(a,a). Complemented adjunction has the ordinary first-order form

    ∀x,y ∃z ∀u [R(z,u) ↔ (R(x,u) → E(u,y))].

There is a short ordinary first-order argument for reverse transport in the member coordinate. It does not yet give the necessary native-calculus adapter.

For any b, choose y with E(b,y), and apply complemented adjunction to any x and this y. The resulting z satisfies R(z,b). If E(b,z), the first transport implication gives R(z,z), contradicting the diagonal theorem. Thus ∀b ∃z ¬E(b,z).

Now assume E(a,b) and R(x,b). Choose y with ¬E(b,y), and take a complemented-adjunction witness z for x,y. The instance at b gives ¬R(z,b). The first transport implication gives R(z,a) → R(z,b), so ¬R(z,a). The instance at a then yields R(x,a). Hence

    E(a,b) → (R(x,b) → R(x,a)).

Two gaps remain separate. First, this derives reverse transport only in the member coordinate. It does not derive R(b,x) → R(a,x), the reverse container-coordinate implication needed for the existing neighborhood-equality interface. Second, the argument specializes a quantified formula containing primitive E. The native calculus has not earned that operation. Using the desired equality interface to justify it would be circular.

Correction after recovering the earlier audit: the archive also contains a full complemented-adjunction countermodel, and a stronger decidable ray model. These satisfy the exact original-point no-SYM theory and refute reverse-container transport. The decidable model rules out its proposed ordinary Q interpretation, including fixed-dimensional quotients and finite parameters. The earlier campaign report had omitted this finding. Thus the original-point214 probe is rejected for that intended interpretation route. This is not a theorem about every possible syntactic consistency reduction or B-provable nonhalting.

The reversed-point215 probe has different status. In ordinary first-order logic, reversed CADJ supplies complements, makes E-related objects have identical R columns, and supplies a row containing each object. Masking reversed CADJ by such a row makes their E columns identical too. Serial E then yields E reflexivity and symmetry. This finite proof is recorded in REVERSED-CADJ-ADAPTER.md. Its native-calculus translation remains open because the ordinary proof uses universal specialization not yet earned by the retained native heads. Both literal tables remain unaccepted.

## What a new point-free design must preserve

Removing object-language variables can shorten a source without preserving the weak-base consistency sentence. The ordinary Q verifier must retain explicit quantified formulas, cuts, and shared proof rows, or provide bounded proof translations to a calculus that does. A proof tree expansion, cut elimination, or exhaustive truth-valuation test is not a substitute.

The explicit-tree valuation version of HCon(Q) is now known to be provable in B in the parent audit. It therefore cannot replace ordinary Con(Q) in this task. No valuation-HCon claim is used here.

One candidate remains the finite equational calculus of relations, with pairing operations translating quantified formulas to variable-free relation expressions. Its obligations are explicit finite Q-axiom translations and bounded proof translators in both directions, including cuts. Ten relation-algebra axioms plus pairing and the Q axioms are not yet an emitted program, and no state estimate is claimed for it. A semantic representation or equiconsistency theorem alone would leave the same internal gap.

The more direct proof-object route keeps the existing ordinary flat-string Q verifier and gives it a regular padded search schedule. The earlier ADDENDUM.md describes how this could admit a small circuit for an exponentially long actual computation. That route still needs a literal compiler, a B proof of the block invariant and circuit adequacy, and a careful comparison with conventional finite-history halting. The circuit protocol is not silently adopted as the user's requested halting sentence.

## Remaining construction obligations

The next accepted candidate must provide a full ordinary-proof calculus comparison in B, a source search complete for those proof objects, and the B-level source-to-literal-halting equivalence without an exponentiation guard or a cut. Its reachable working-state count must then be measured. The current evidence supports no claim that 190 is impossible, and no claim that it has been achieved.

No Lean files, old reference files, external repositories, or automations were changed.
