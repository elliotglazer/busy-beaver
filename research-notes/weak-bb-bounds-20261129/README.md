# Numerical independence at 187 and 217 states

Let E denote elementary function arithmetic and B denote IΔ₀ + Ω₁. Write Con(T) for ordinary first-order consistency with unrestricted cuts. BB counts steps from blank tape for a binary machine with k working states and a separate halt state. An exact value includes an upper bound on the duration of every complete first-halting history. We use the [full rectangular history convention](../sefa-bb-determination-20261127/q/b-bb100000-20261127/EXPLICIT-EVENT-UPPER.md).

| Metatheory | Theorem about ordinary proofs | Machine |
|---|---|---|
| E + Con(E) | No E proof gives an exact numeral value or a numeral upper bound for BB(187). Unary and ordinary binary numerals are covered. | [Pointed-adjunction table](../pointed-adjunction-20261128/machine-187.tm) |
| B + Con(B) | No B proof gives an exact literal successor-numeral value or such an upper bound for BB(217) or BB(218). | [Q217](q217.tm) and [original Q218](../../machines/q218/machine.tm) |

Each assertion quantifies internally over all proposed proofs, including proofs of incorrect values. For every fixed larger state count the same argument uses the witness padded by unreachable states, with the halt label renamed. Thus the bounds on the least state counts are 187 and 217 respectively. Optimality is open. The [independent audit](AUDIT.md) covers the proof transformations and reports the implementation checks. Both conclusions have paper proofs.

## EFA and the 187-state machine

Let H denote a full first halt of the 187-state table. The [191-state manuscript](../bb191-independence-20261128/bb191.pdf) proves two elementary proof transformations for its six-head search. The [187-state implementation](../pointed-adjunction-20261128/README.md) runs that search, with the same register engine and elementary physical simulation bounds. Thus E proves both that a Q-refutation yields H and that H yields an ordinary E-refutation. It follows that E + Con(E) proves nonhalting, and that E proves nonhalting implies Con(Q).

The remaining argument requires a statement about *codes* of E-proofs of Con(Q). Visser gives a fixed interpretation of E + ¬Con(S¹₂) in E, for ordinary unrestricted consistency. E proves Con(Q) → Con(S¹₂). Consequently an E-proof of Con(Q) yields a contradiction in the interpreted extension, hence an E-refutation. For verification inside E, use a finite presentation of E and fix proofs of the finitely many interpreted axioms. Translate logical rules using shared earlier lines. For bounded-induction scheme inputs the finite-domain evaluator and formula-specific bounds in the [proof translation](../bb191-independence-20261128/pa/191-interpretability.md) give an elementary bound on the *written proofs*. Generating a term for an iterated bound only requires printing its syntax. These proof transformations are verified using bounded induction in E. Thus E proves Pr_E(⌜Con(Q)⌝) → Pr_E(⌜⊥⌝). [Visser, §5, p. 415](https://doi.org/10.1007/s11225-012-9385-z)

Work now in E + Con(E). Given a purported E-proof of a numeral upper bound b, simulate the table through b moves. Nonhalting gives a surviving prefix. E can print a proof of this finite fact, including the determinism argument excluding each earlier halt. The simulation, its rectangular history, and the proof have elementary bounds in b, also when b is supplied as a binary numeral. Appending the claimed upper bound yields an E-proof of nonhalting, then an E-proof of Con(Q), then an E-refutation. This contradicts Con(E). An exact value gives the required upper bound by conjunction elimination.

## B and the 217-state machine

The [Q218 paper argument](Q218-cut-independence-in-B.md) proves in B + Con(B) both that Q218 runs forever and that B has no proof it runs forever. The numerical deduction uses the fact that a supplied proof with a literal successor numeral n contains at least n symbols. This pays for the n-step computation and for a B-proof of survival, even for a nonstandard proof. A claimed upper bound would then yield the forbidden B-proof of nonhalting. This same payment argument does not establish the internal binary-output version for B.

For Q217, fold original state 213 into 206 and decrement every label above 213, including halt. The only entrance to 216 is (199,1), which writes 1 and moves left. The only entrance to 213 is (216,0), which writes 0 and moves right, returning to that 1. Thus 213 always scans 1. On 1 the two original states have identical transitions. All other rows agree under the projection. This proves equality of the two runs' tapes, head positions and halting times from blank tape.

B can verify both maps on supplied histories. Forward, relabel the control in each row. Backward, start with original state 0, and compute the next original control from the original control and the scanned bit of the supplied row. The two-step entrance invariant just proved verifies the projected transition. Bounded induction checks the row index, the tape and the head. The computation needs one fixed-width control per row and the space for its copied rectangle, polynomial in the supplied history's bit length. Thus B proves equivalence of the two full halting predicates. A B-proof of Q217 nonhalting would give one for Q218. Apply the numerical argument to Q217 itself to reach 217 states. The archived candidate named q217-ps0 has different bytes.

## Reproduce the table checks

From the repository root run:

```sh
node research-notes/pointed-adjunction-20261128/verify.cjs
python -B research-notes/weak-bb-bounds-20261129/verify_q217.py
```

The Q217 checker regenerates all 434 rows in memory, compares them with the supplied file and computes an inductive closure on radius-one head windows. The only omitted Q218 arm is (213,0). Its output table has SHA-256 `6bdf132a401ae70f93148be847ecd978738751c30cbb686c9b18556d09c35423`.
