# Identity of the two refutation predicates

At commit `8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0`, the ZF207 source defines a refutation as an `ExactHistory` containing 1. At commit `88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc`, ZF192 uses the same definitions. The receipt records the four file pairs, the Git blob IDs and the sixteen declarations compared.

* `cantor` has identical arithmetic on the two sides.
* `impCode`, `memCode`, `allCode` and `eqCode` coincide. All six head codes, `rho8Code` and `pointedGateCode` then coincide, including binder order.
* `ExactAxiom` has the same zero axiom, numerical guards and disjuncts. `ExactHistory` checks axiom introduction, modus ponens and generalization against the same earlier entries. `ExactProvable` existentially quantifies a history containing the requested formula.

The comparison extracted the full declaration, including its indented continuation lines, from each pinned file and compared the strings. Its significance inside ZF is mathematical. Substitution of the matching definitions gives equal axioms for all natural parameters. Induction on the length of any coded formula list gives the same validation of every entry. If one presentation uses a different code for lists, decode, copy each entry and encode again by finite recursion in ZF. The existence of a refutation is therefore equivalent in ZF.

Consequently the historical ZF-internal proof for this calculus and ordinary Con(ZF) applies to ZF192's calculus. The physical-to-calculus theorem for the literal table is a separate dependency. See `consistency-calculus-20261119/zf/ZF-INTERNAL-EQUIVALENCE.md` for the historical Henkin argument and its two directions.
