# Construction and verification notes

This is a mathematical handoff for the [164-state Laver machine](machine.tm). The [paper](LT164.pdf) and the original companion proofs in [the archive](LT164-evidence.zip) give the arguments. This note reconstructs the development and records the boundaries of the checks.

## Why search for proofs?

A program that finds the first level with period at least a fixed threshold is a finite-input search. Even the totality of the corresponding program on arbitrary inputs is a different assertion from halting on the blank tape. The construction uses an eleven-scheme numerical calculus instead. Its one halting trigger is a derivation of the raw code 2, which asserts equality of the points named by the raw integers 0 and 1.

The power of this short program comes from combining two uses of the same numbers. A raw integer can name a point or a unary map. Equal points need not give interchangeable map labels. The challenge is one fixed point for each unary map. A first change or the constant case verifies it in arithmetic. In the other direction that equation, the diagonal law and iteration recover equality tests and induction. A stronger version takes a parameter as a second input to the challenge. The original comparison proof in Diagonal.pdf treats that 167-state variant separately.

The table recurrence runs backwards. Injective pairing provides arbitrarily long segments of the reverse calculation, while the escape clause aligns a segment with the standard table. A left-distributivity argument then yields a witness for the next period threshold. This is how an apparently general algebraic calculus obtains the specific Laver oracle.

## Physical construction

The [NF130](https://github.com/wlad-svennik/notes/tree/b09ba648e2c780902baed22d7158aa87188dd950/nf-bb130) and [NF132](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210) controllers provide the machine lineage. The [fixed-input Laver evaluator](https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/q5-27/proof.md) motivated the reverse recurrence. The logical argument assumes no NF axiom.

The final compression kept the 219-letter program of a 166-state candidate. The selected parse has 84 internal grammar nodes, of which five reuse hardware states. The construction count went from 184 to 181 after reachability and to 164 after 17 identifications. The release freezes the result called qc0-164. A separate table with the same count and word has a different launch and digest. It must not be substituted in this proof.

The proof uses the final transition graph directly. The launch reaches state 98 after 431,118 moves. Its cut separates the one-time initialization from repeated execution of the numerical controller. The main replay checks 1,551 increments and 1,365 tests with a common entry. The independent replay caches equal routing requests. Its 3,998 distinct computations account for the 4,282 worklist entries checked by the main replay. Both check 2,916 issued sites. The cutoff in the launch rediscovery utility is only a limit on a finite search for this entry.

## Proof dependencies

Read the following filenames relative to the extracted archive.

| Claim | Evidence |
|---|---|
| Literal interpretation of the transition table, launch and all subsequent controller phases | `micro/challenge/qc0-164/companion.pdf`, `check.py`, `audit/replicate.py` |
| Elementary bounds on translations between a numerical derivation and a binary computation | `transfer/ControllerTransfer.pdf` |
| Numerical alarm implies an ordinary refutation, and interpretation in IΣ₁ + LT | `transfer/Ordinary.pdf` |
| Algebra and finite-table identification | `Diagonal.pdf` §§3–6, main paper §§5–6 |
| Ordinary unrestricted cuts and the distinction between the two consistency sentences | `transfer/Dispatcher.pdf`, `transfer/RelativeHerbrand.pdf`, main paper §§6–7 |
| Finite diagrams for Wholeness and the five applications | `transfer/PrimitiveTrials.pdf`, `transfer/InternalTransfer.pdf`, main paper §8 |

The earlier approaches using full induction or a completed maximal congruence do not by themselves justify the EFA claim. The replacements are finite propositional diagrams, a linear-cost transformation for each discharged bit, and specialization of one fixed primitive recursive proof to a finite signature. These steps keep a large witness as an unevaluated term. The different argument for IΣ₁ + LT can actually eliminate cuts with a variable rank bound. Section 7 explains why the resulting distinction is intrinsic for these ordinary proof presentations.

The lower-theory transfers require the fixed-list construction in the paper and [Hu's comparison arguments](https://hexagonmath.org/pdf/2612.03816v1). Relative consistency strength alone would not justify transferring a Busy Beaver upper bound.

## Verification scope

Python checked the exact data and independent replays. The optional Lean build checks component theorems and reports their axioms. It does not certify the full launch by a kernel theorem or the infinite controller simulation. There is no end-to-end formalization of the EFA printers, cut separation or the Wholeness transfer. These are mathematical proofs. The archive contains the frozen machines and replay programs. It omits optimizer scratch data, duplicate layouts and abandoned proof attempts. The search itself is not needed for verification or claimed to be exhaustive.
