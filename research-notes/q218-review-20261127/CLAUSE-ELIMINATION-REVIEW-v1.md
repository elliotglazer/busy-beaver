# Independent review: paid clauses and bounded-width elimination

Date: 2026-11-27. This is an additive review after the frozen v6 snapshot.
Target remains ordinary shared-line Hilbert/G consistency of Q over
B = IΔ0 + Ω1, and a fixed blank binary machine with literal flat histories.
No machine or unconditional refutation-search coverage is certified here.

## Reviewed source and executable evidence

The exact source hashes are in clauses-independent.json. The reviewed versions are:
- clause_saturation.py: 25f72d70b1090f84d5d1f8fd74dc9633279fe7a8b97485449c8a0068f51553ad
- clause_hilbert.py: d36d7a0d3a1ff22c62b5ff416a5ad9811e7558cabc82056f77748fb52828d7b4
- elimination_phase.py: 7bbfd51b5f44f7c11db8d1dff606faf8d3bb2a0031e8bbcba3df5bcfc9a51a71
- seeded_bank.py: 511043ec84a6792d2b36e8736969ebb1f41ccb2bf8476f5df7d09af07b9b7ea5
- theorem_bank.py: dae3cca8d3c6f1aeb73aa48ca97e89aff3500c329480a720bd4f8ec7a8f4760b

check_clauses_independent.py uses relative sibling imports and a separate
truth-table oracle and reverse-elimination model constructor. Its successful run
checked 1,830 CNF/query cases, including every two-atom CNF; 234 definition proofs
with shared/aliasing formula arguments; and 147 resolution proofs after explicitly
discharging both assumed premise clauses. The latter checks actual original Horn
rows, not trusted derived-rule labels. Six negative controls reject cyclic D,
a chart from another dictionary, and invalid endpoint indices.

The author's fixture suites also passed in this review: a transitive equality
implication absent from the D-only chart is obtained through 299 width-three
clauses and 2,501 original Horn rows; its GEN consequence uses 2,535 rows.
Elimination fixtures check 486 truth-table queries and 64 nonvacuous GEN levels
at induced width two. These examples demonstrate an extension of the finite
named-only chart, not complete ordinary-Q coverage.

## Gate definitions and extraction

A paid Boolean variable is a canonical identifier of one actual typed formula
node in the guarded acyclic dictionary D. For c = I(a,b), the three clauses are
(-c,-a,+b), (+c,+a), and (+c,-b), with duplicate literals removed and tautologies
discarded. Each interpreted clause is an ordinary propositional theorem because
c is exactly a -> b. No independently chosen extension definition is assumed.

The printed clause is the right-associated implication of complements to False.
Positive singleton +A is therefore double-negated A; extraction pays the
classical double-negation elimination using Peirce. Negative False is False ->
False. GEN consumes a positive singleton proof, eliminates its double negation,
uses the original theorem-GEN rule, then reconstructs a positive singleton.

The source constructs fresh finite Horn-DAG proof objects, rather than unfolding
the formulas denoted by gate identifiers. The previously reviewed DAG-UI and
DAG-QUANTIFIER bridge is still required to obtain ordinary G proof syntax.
Shared proof rows alone would not justify that step.

The guarded search entries validate D through compute_seed. During this review
the extraction entry was strengthened to validate D, require chart.domain is D,
and reject an invalid end index. The cyclic-dictionary negative control now
fails at that entry. This review does not claim that the earlier guarded search
accepted a cyclic input; its validation was already present.

## Elimination and cost

For a supplied paid set P, setup requires False and closure under immediate
children of every visible implication. A universal formula may be an opaque
propositional atom; a GEN edge is enabled only if both its body and shell are paid.
All source syntax still lies in the full valid D.

A supplied elimination order is checked as a permutation of P. Its induced width
t is checked on the primal graph of the actual paid definitional CNF and seed
units. Newly derived units do not enlarge that graph. The deterministic
minimum-degree heuristic is one possible order generator; no optimal-width
search is asserted.

To query +A, postpone A to the end of the same order. At every other elimination
step, each new edge between vertices other than A is already a fill edge at the
corresponding original step: the previously eliminated set is a subset of the
original set. A itself adds at most one neighbor. Thus the modified width is at
most t+1. Exact resolution eliminates all other variables. The remaining empty
clause detects inconsistency; the remaining positive unit detects entailment of A.
This equivalence was checked against the independent truth-table oracle.

A bucket has at most 3^(t+2) distinct non-tautological clauses; pairing clauses
costs at most a fixed exponential in t. There are polynomially many vertices and
at most K successful new GEN units, with polynomially many projection queries.
Scanning a global clause store adds only polynomial factors. Consequently total
work and clause-record storage are poly(K) times c^t for a fixed c, not K^t.

The local Hilbert printer also costs poly(t) times c0^t per resolution record.
Its proof under the complementary literals has polynomial length before closing;
each deduction transformation multiplies the row count by at most a fixed
constant, and at most t+2 complements are discharged. Clause formulas are DAG
chains of O(t) new nodes over the paid roots. Earlier clause proofs are references,
not copied by these local discharges. Thus t <= C log(n+2), K <= poly(n) gives
polynomial total ground-DAG output and runtime, followed by polynomial ordinary-G
output through the existing specific DAG bridge. The constants depend on C.

This charges the full global dictionary, chart, clause database, predecessors,
proof output and model data. A small local interface is not the whole machine
configuration. No binary transition table or control-state count has been priced.

## Conditional whole-refutation coverage

Here is a sufficient condition, weaker than paying every MP minor.

Fix D and a visible paid set P with the preceding conditions, and include Z in
the full dictionary. Suppose some ordinary Q refutation r has:
1. Every nonpropositional axiom head (UI, QK, V, and the fixed EQ/Q heads) paid.
2. The premise and conclusion of every retained GEN row paid.
The ordinary K, S, Peirce, EF and MP intermediate formulas may be outside D.

The paid nonpropositional heads are derived by the full original D chart. For UI,
a nonvacuous substitution term occurs literally in its target and hence in D;
replace a vacuous annotation by Z. The preceding axiom-subobject/auxiliary-rule
argument supplies the finite Ne/NT/NF/ST/SF derivations. This is an exact source
condition, not a new extra axiom in the search.

Run exact propositional projection and add eligible GEN consequences to a fixed
point. If no contradiction is found, recover one model of the final seed CNF.
For every eligible GEN shell still absent, recover a model of that same CNF
falsifying its body. Such a model exists because otherwise the exact projection
would have added that shell. There are at most K+1 models, each K Boolean bits.

Reverse Davis-Putnam reconstruction is explicit. Store each eliminated pivot's
positive and negative clauses. Starting with the chosen final query value, walk
backward. A positive clause whose remaining literals are false forces true;
a negative such clause forces false. Both cannot occur, because their resolvent
would be false in the already constructed assignment. Choose either value when
neither is forced. This is polynomial in the recorded bounded-width computation.
The independent checker contains this model constructor. The reviewed author
elimination source did not yet return the family; that additive implementation
must be reviewed separately.

Extend each member of this finite family over the supplied ordinary proof:
a paid nonimplicational formula receives its paid value; every other
nonimplicational formula receives a fixed value consistently by literal syntax;
implications are evaluated recursively. False is paid and false. Paid implication
values agree by their actual gate definitions and Boolean-child closure.

Induct over r that every derived formula is true in every family member.
Propositional axioms and MP are immediate, and nonpropositional heads are seed
units. For GEN, if its shell is present, it is true in all models. If absent,
the selected model falsifying its paid body contradicts the induction hypothesis
on the premise. This proves no such r exists if the phase reaches a satisfiable
fixed point. A single chosen model would NOT suffice for the GEN argument.

All induction is over supplied finite proof fields, arrays and the explicit
polynomial model family. This is a feasible B paper argument; it does not
materialize all 2^K assignments, assume collection of arbitrary witnesses, or
replace ordinary Q proof syntax by a stronger compressed proof predicate.

For a uniform blank search the missing hypothesis is substantial: a fixed unary
phase generator must produce polynomial-size D_n and P_n and a checked order of
width O(log n), and B must prove that every ordinary Q refutation p supplies an
appropriate phase of polynomial size in |p| containing the nonpropositional and
GEN boundaries of some alternate refutation r. This review proves the conditional
phase theorem, not that boundary-coverage assertion. A p-dependent dictionary,
an existential low-width order not produced by the algorithm, or an external
equiconsistency does not discharge it.

There is no asserted general Frege-to-bounded-width conversion. Arbitrary
propositional rows are handled only after the paid boundary condition, by the
finite-model argument just given. There is no general obstruction to other
machines or other scheduling mechanisms here.
