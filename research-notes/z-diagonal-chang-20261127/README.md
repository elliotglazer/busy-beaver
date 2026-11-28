# Weakened K schemata for Zermelo set theory

The smallest table here has **352 working states**. The literal diagonal restriction of Chang's pointed K hull takes **381** with a strengthened Infinity axiom. Both constructions dispense with a separate deletion axiom. The set-theoretic arguments concern ordinary Z with full first-order Separation, Infinity and Foundation, without Choice or Replacement.

| Set axioms compiled alongside the logical heads | Working states | Native instruction windows replayed | Covered physical transitions |
|---|---:|---:|---:|
| Extensionality, ordinary Infinity, unpointed power-bounded comprehension | [352](direct/best/power.tm) | 16,472 | 717 |
| Extensionality, transitive self-omitting inductive seed, diagonal K | [381](direct/best/diagonal-seed.tm) | 23,410 | 773 |
| Extensionality, ordinary Infinity, one-point deletion, diagonal K | [437](direct/best/diagonal-fallback.tm) | 25,356 | 885 |

These are literal binary tables with start 0 and halt at the first unused state number. Every listed build includes the two guarded atomic vacuity axioms and primitive equality symmetry. The files in [direct/best](direct/best) give the table, numerical axiom program, projection certificate, SHA-256 and layout parameters for each row. The state counts and finite checks reproduced. The set-theoretic equivalences and the adaptation of Chang's proof search are manuscript arguments. End-to-end Lean verification and the internal PRA bound for these exact histories remain open.

## Two restrictions on K

In the literal diagonal restriction the relation has the form R(u,v) iff u=v and θ(v). It gives comprehension with one compulsory extra element

    ∃c ∀x [x∈c ↔ (x=a ∨ (x⊆a ∧ φ(x)))].

A countermodel shows why one cannot simply subtract a. Over a transitive self-omitting inductive seed one can *interpret* the subtraction by using a canonical marker as the extra element and ignoring it in the interpreted membership relation. A bounded code for every interpreted subset supplies Power Set. [Diagonal interpretation and countermodel](DIAGONAL-INTERPRETATION.md)

Dropping the compulsory element gives the smaller unpointed scheme

    ∃c ∀x [x∈c ↔ (x⊆a ∧ φ(x))].

In this formula φ can have unbounded quantifiers and arbitrary set parameters. The emitter uses two implications equivalent to that scheme as φ varies. Z proves the scheme by Separation from the power set. In the opposite direction one interprets Z in the union, as a definable class, of the finite power-set stages above the internally constructed ω. Every finite-stage graph has a bound and successor stages are unique. The proof does not collect the stages in a set. The explicit-deletion row recovers the same unpointed filter by keeping the marker if φ(a) holds and deleting it otherwise. [Unpointed interpretation](POWER-BOUND-INTERPRETATION.md)

## How to reproduce the results

Run from this directory with Python 3.10 or later, with assertions enabled. The released results were replayed with Python 3.14.

```text
python -B check_interpretation.py
python -B backend/check_cfg.py
python -B direct/check_labels.py
python -B direct/check_prefix.py
python -B direct/check_cut.py
python -B direct/replay_winner.py
```

The first script checks finite fixtures for the tagged interpretation and the deletion counterexample. The proofs about arbitrary sets are in the notes. The second reconstructs Chang's old tree semantics and compares all 4,339 arithmetic successors at 3,037 old/new sites. The label check verifies the explicit renaming of the donor’s variables. The cut check decodes the replaced 141-operation suffix against the pinned original K formula. The final check rebuilds each numerical program and address tree, independently decodes its axiom bundle, executes every control window, checks each final projection equation against the exported rows, rejects a corrupted transition and compares the entire initialized tape after 44,269 steps. A prefix of the blank run is only a startup check.

The [calculus adaptation](NUMERICAL-CALIBRATION.md) identifies a hidden dependency of Chang's backwards equality transport on the original hull, and explains why the new logical projection suffices. Inputs in [inputs](inputs) and the [upstream logic excerpts](upstream-logic) preserve the donor source data and binding files used by the checkers. Chang's MIT notice is included. The input `source.json` is the site graph from the [ZF192 donor](../../machines/zf192/README.md). The ZF207 source tree and ZF209 arithmetic bindings are used to identify and check the AX instructions against that graph. These are independent builds of new tables on the same backend. Chang's Lean results concern the original gate.

[Finite verification receipt](replay_winner-receipt.txt) · [Control-flow receipt](check_cfg-receipt.txt) · [Original formula and cut](check_cut-receipt.txt) · [Interpretation fixtures](check_interpretation-receipt.txt)
