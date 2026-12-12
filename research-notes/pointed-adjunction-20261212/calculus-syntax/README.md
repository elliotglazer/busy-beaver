# Three leaves for adjunctive set theory

[Proof and scope](proof.md) gives the two implications between ordinary Q inconsistency and native derivability of the numeral 1 in EFA. It also gives the native-to-Q translation in B. The reverse proof uses one movable control per ordinary variable, so a temporary can copy a column exactly before adding a point. The other direction factors through three fixed first-order sentences. The paper gives an elementary bound with unrestricted cuts and uses fixed published interpretations between Q and adjunctive set theory.

[The postfix word](gate147.txt) has 135 characters. Its name denotes the size of the associated [binary transition table](../efa/release147/machine.tm). The code in this folder checks the logic supplied to that implementation. See also the [arithmetic bounds](../b/three-leaf-resources.md) and the [finite target interpretation](../b/finite-U.md).

## Replay

Use Python 3.10 or newer with its standard library, keeping assertions enabled. From this directory run

```sh
python -B run_tests.py ../efa/release147/formula.txt replay-local.json
```

Compare the JSON to [the reference receipt](replay147.json). To generate and independently replay the larger intermediate proof record use

```sh
python -B certificate.py gate147.txt proof-local.json
python -B check_certificate.py proof-local.json ../efa/release147/formula.txt
```

The proof digest uses compact ASCII JSON with a single LF. The word digest omits surrounding whitespace. Without arguments the generator uses the 147-state word. For an alternate word, use the full fixed prefix for generalization and the two unchanged leaves. The current verifier requires that prefix verbatim.

## What the checks establish

* [arithmetic.py](arithmetic.py) contains a fair enumerator of literal natural-number derivations. The short run rechecks 199 new proof lines over stages 0 through 2, 120,000 constructor instances and 33,280 list cases. The ordered axiom bootstrap builds 133 distinct numerical lines for seven identities. Its tests include the inequality on each ordered leaf. Finite search results alone imply no nonhalting claim.
* [basis.py](basis.py) expands condensed proof terms to raw implication and detachment trees. It checks the symbolic zero-or-subterm justification for every ordered leaf of weakening, sharing, identity, Peirce and five additional rules. The [paper](proof.md#why-the-propositional-proof-checks-suffice) explains the resulting admissible implication truth-table rule.
* [certificate.py](certificate.py) builds the proof record and [check_certificate.py](check_certificate.py) checks it without invoking the generator. Constructor DAGs denote exact label numbers via disjoint injective tags. The three formal placeholders occur only within reusable unguarded templates. Each generic template may use hypotheses representing supplied theorems. An application checks the substituted hypotheses first. The verifier prevents guarded G, whose side condition might be lost on arbitrary instantiation, from being used in a reusable template. It rechecks positive implications by truth tables over opaque atoms, independently of the generator's binary decision diagrams.
* The 11 exact targets use six concrete movable labels. They cover both translated AS axioms, the three equivalence laws, preservation of membership in both arguments, uniqueness and existence of representatives, copying and an example of instantiation through another binder. In all, 35,084 steps include 166 G leaves and 73 fusion leaves. The largest propositional inference has 13 opaque atoms.
* [run_tests.py](run_tests.py) checks all 256 truth tables for a source formula varying with both the output and the point on a row of width two. Both saved points, all four old rows and both C values produce 8,192 checks. It also rejects 11 deliberate corruptions. The test for replacing the boxed upper test by a raw one has a concrete failure in [the variant discussion](proof.md#variant-checks).

These certificates cover fixed symbolic deductions. The conclusions about unbounded proof inputs, the two fixed interpretations between arithmetic and AS, the internal resource bounds and the transfer to Busy Beaver remain paper arguments. This package does not assert EFA proves the native search equivalent to ordinary EFA inconsistency.
