# Independent review: direct theorem clauses and Horn backdoors

2026-11-27. Additive to the clause-elimination review; no earlier files changed.
Reviewed horn_backdoor.py:
2a755e5e1959ee360b06acc1fd514395fb8cf3f82e816d0f99b9f66a4c78ed02.
Imported clause_hilbert.py remains d36d7a0d3a1ff22c62b5ff416a5ad9811e7558cabc82056f77748fb52828d7b4.

## Actual clause sources

The dictionary and visible implication-child closure are checked through the
same setup used by elimination. Every visible implication keeps all three paid
definitional clauses. No incompatible definitions or free extension predicates
are introduced.

The new source also reads an actual previously proved Th header as a right
implication spine. An antecedent must be a visible formula A or the literal
negation A -> False of a visible formula. The tail must be visible or False.
The resulting clause is logically equivalent to the exact proved spine.
The source records that proof row, its literal antecedents, and its tail.
Long spines remain allocated in full D even when their outer implication nodes
are not visible Boolean gates. A Q node is still an opaque propositional atom.

The implementation stops parsing when it reaches an already visible formula;
that formula is then one paid atom, with its actual implication definitions
present if appropriate. It does not choose two inconsistent readings of a node.

This can avoid unnecessary non-Horn definitional clauses for outer theorem
spines. In the author's checked QK examples, direct source clauses are Horn:
65 active atoms yield a zero-size backdoor, while the particular full-gate
minimum-degree order has width seven. This is a finite example, not a theorem
that every Q proof admits such a paid corpus.

## Algorithm and original proof output

The co-positive graph joins variables appearing positively together in a clause.
Endpoints of a maximal matching form a vertex cover: an uncovered edge would
have been disjoint from the matching when considered. Every vertex cover meets
each matching edge, so this cover has size at most twice optimum.

After assigning these b variables, each residual clause has at most one positive
literal. Positive unit propagation computes its least Horn model, with remaining
variables false; a violated negative clause detects failure. A negative query
unit is simply another fixed initial assignment. Branching over the 2^b
assignments therefore gives an exact SAT/entailment procedure for this clause
set. Adding theorem-GEN units does not enlarge the co-positive graph.

Every propagation step prints a derivation using the exact source spine under
its complementary literals. To derive a unique positive head, the source uses
a fresh local proof block, discharges only the new negative-head assumption,
and applies classical double-negation elimination. It does not re-discharge the
whole previously accumulated branch proof at every unit step.

Each completed branch ends in False. Successive Peirce/double-negation
combinations discharge one backdoor literal per level. The query assumption is
discharged afterward. All surviving source stubs point to previously proved
original Horn rows. The final global proof is checked against the original
49-rule matcher.

This gives polynomial work in the explicit corpus and at most c^b proof-printing
overhead, for a fixed c. The source spines have at most |D| nodes; duplicate
literal occurrences are handled through repeated use of the same assumption.
With b = O(log n), polynomial |D| and a fixed unary corpus generator, both search
and ground proof output are polynomial in n. The ordinary-G bridge is still the
specific reviewed Horn-DAG bridge, not formula unfolding.

The direct-Horn lane is complementary to induced-width elimination. In
particular, each paid implication c=(a -> b) contributes the co-positive edge
c--a from (+c,+a). Many disjoint such gates force a large backdoor even when the
primal graph has small width. No universal reduction in search cost follows.

## Independent executable evidence

check_horn_backdoor_independent.py is portable and writes
horn-backdoor-independent.json. It passed:
- all 1,536 two-atom CNF/query cases, including empty clauses, against independent
  truth tables;
- the matching-cover bound and the residual Horn condition;
- 86 successful proof constructions, followed by explicit discharge of the
  assumed source clauses and checking every resulting original Horn row.
The proof fixtures include A and Not(A) as separate paid identifiers and queries
which themselves belong to the backdoor, testing collisions in source formulas
and duplicated branch/query assumptions.

The author's suite was also run: 270 Boolean comparisons and a genuine quantified
transitivity theorem with 8,359 original Horn rows. These are finite regression
checks supporting the reviewed source construction, not tests of unbounded Q
consistency.

## Coverage remains conditional

The finite countermodel-family argument from the preceding review applies with
one relaxation: a nonpropositional ordinary axiom head need not itself be visible
if it lies in full D and parses into one of the exact source clauses. Its truth
under the extended assignment is then equivalent to the seeded clause.
Every ordinary GEN premise and result must still be visible, and visible
implications must have paid children and their actual definitions.

At a final fixed point, retain one satisfying assignment and a falsifier for
each absent eligible GEN body. Models obtained before later GEN additions cannot
be reused without checking the final seeds. The final no-addition pass suffices.
The reviewed horn_phase returns proof/status data, not this family; returning
and independently checking that additive family is a separate implementation
step. The paper argument itself does not require an exponential collection.

The unresolved global obligation is still a B-provable unary corpus/boundary
coverage theorem with logarithmic computed backdoor size, or another sufficient
search bound. No new fixed binary TM, transition-table state count, unconditional
ordinary-Q completeness theorem, or general impossibility result is certified.
