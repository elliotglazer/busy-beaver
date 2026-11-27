# MP-minor pools suffice for finite-domain proof search, v2

27 November 2026. Independent constructive proof of the reduction proposed by
q183. The independent Q reviewer checked the source-rule cases and the
GEN-chain argument. This is a supplied-pool sufficiency theorem, not the missing
uniform unary-pool coverage theorem.

## Ordinary proof conventions

Use the fixed unrestricted ordinary G Hilbert calculus already pinned by the
campaign. Its logical heads are K, S, Peirce, explosion, variable/term UI,
universal distribution and quantifier vacuity; the nonlogical heads are the
six fixed equality axioms and seven fixed Q axioms. The inference rules are
MP and closed-proof GEN. Formula sharing is only earlier-row sharing.

Given a refutation, truncate at its first literal False row. Retain exactly
the ancestors of that row under its actual MP/GEN references, preserving their
order and updating indices. Every remaining row has a dependency-use path to
that first False. There is no earlier row with formula False.

All formula fields remain ordinary unrestricted formulas. A vacuous UI
annotation will later be changed to the zero term, without changing its
formula field or its premise references.

## Optional compact labels

The current Horn label objects use O/L/R binary paths. Their total structural
size is already polynomial in the printed binary label lengths. A claim in the
previous draft that these were unary O/S objects was incorrect. It is corrected
here; the logical decomposition does not depend on that claim.

One can additionally globally rename labels by a finite
injective map. Fix every label appearing in the finitely many exact Q/EQ
axiom arrays. Map all other labels occurring anywhere in the supplied proof
or its annotations to consecutive unused indices above that fixed set.

This leaves the fixed theory rows literally unchanged. It preserves every
logical schema, MP and GEN. Injectivity preserves free-variable absence and
the free-for test. Structural induction proves that this renaming commutes
with literal free substitution, so each UI row remains exact.

This compaction needs no bound/free namespace split. It introduces no extra
proof rows. It makes every retained label O(n) as a number, where n is the
original proof bit length. The predecessor closure of the consecutive label
range stays inside that range. Its canonical O/L/R label DAG therefore has
O(n) nodes, with O(log n)-length individual paths. The proof's explicit syntax
also has polynomial size. Compaction is optional for polynomiality; it gives
a convenient bounded label range.

The reduction below also applies to the separate bound/free normalization
printer. In that case it includes the opposite-namespace UI rows inserted
by GEN repair; no simple namespace orientation is assumed.

## The minor pool

Let U be the downward structural closure of all formula objects used as MP
MINORS in the retained proof, together with the permanent O, Z and F objects.
Here O is the zero label object and Z is the arithmetic zero term. They are
distinct from the False formula F.

Downward closure includes every formula subobject, term and label object.
Let K be the number of nodes in this canonical dictionary. Later generation
uses this frozen U. Newly generated axiom objects are not fed back as new
parameters for another unrestricted generation round.

Call a formula a right spine over U if either it belongs to U, or it is
I(A,B), where A belongs to U and B is a right spine over U.

## The GEN-chain and right-spine lemmas

Every retained GEN conclusion belongs to U.

Indeed, a GEN conclusion is universal, so it cannot be an MP major, whose
outermost connective is implication. It also cannot be the final False.
Choose a retained use. It is either an MP minor, or another GEN input.
Following the latter choices strictly increases row indices. Eventually a
universal formula is used as an MP minor. Every earlier member of the GEN
chain is its subformula, hence belongs to U.

The same argument shows that any retained formula used as a GEN input is
in U. A formula used as an MP minor is in U by definition.

Every retained formula is a right spine over U. Follow a use path toward the
final False. If the formula is used as a minor or a GEN input, the preceding
paragraphs put it in U. Otherwise it is an MP major I(A,B), its minor A is
in U, and its consequent B is the later retained conclusion. Continue with
B. Row indices strictly increase, and the last possible formula is F in U.
Reverse induction along this path proves the claim.

An immediate consequence is that EVERY term and label occurrence in a
retained formula field belongs to U. An implication spine adds implication
nodes only. All term and label nodes occur inside one of its U components.

This conclusion concerns formula fields. An arbitrary vacuous UI annotation
can contain unused terms and labels not appearing in any formula. That is
why the annotation replacement below is explicit.

## Recovering the parameters of each axiom

If an axiom root already belongs to U, all its parameters are its subobjects
and are available. Otherwise use its right-spine structure.

K: A -> (B -> A).
The first left operand gives A in U. The tail is either in U, or its next
left operand gives B in U.

S: (A -> (B -> C)) -> ((A -> B) -> (A -> C)).
The first left operand contains all three parameters, so A,B,C are in U.

Peirce: ((A -> B) -> A) -> A.
Again the first left operand contains both parameters.

Universal distribution:
All x (A -> B) -> (All x A -> All x B).
Its first left operand contains x,A,B, so all belong to U.

Vacuity: A -> All x A, with x absent freely from A.
The first left operand gives A in U. The tail is universal and cannot be
a nontrivial implication spine, so All x A belongs to U and contains x.

Explosion: F -> A.
A retained explosion row cannot be used as an MP major, because that would
require an earlier False minor, contradicting the first-False truncation.
It must therefore be used as a minor or as a GEN input. Its entire root is
in U, including A.

UI: All x A -> B, with B literally A[t/x] and the original free-for test.
The universal source All x A belongs to U. If substitution is nonvacuous,
the term t occurs literally as a subterm of B. The term/label consequence
of the right-spine lemma therefore puts t in U.

If substitution is vacuous, change its annotation to Z. The formula B remains
literally A, the zero term is free for x, and the displayed UI formula and all
references remain unchanged. Thus every UI row may use a term in U.

The fixed Q/EQ axiom roots can simply be included in the generated dictionary
as a constant finite set. No parameter search or new arbitrary axiom instance
is needed for those rows.

These cases exhaust the original source rules. The UI argument uses literal
free substitution and therefore covers shadowing and the GEN repair rows
regardless of which namespace their binder and substituting term use.

## A polynomial dictionary generated from U

Define D(U) by the following deterministic finite construction.

1. Start with the frozen downward-closed U and the finitely many exact Q/EQ
   roots with their subobjects.
2. Instantiate K, S, Peirce, explosion, distribution and vacuity using parameters
   from the correctly sorted formula/label objects of U. Check their actual
   side conditions. Store the resulting heads and their structural subobjects.
3. For each universal source All x A already in U and each term t in U, compute
   literal A[t/x] when the free-for test succeeds. Add the corresponding UI head
   and all newly constructed subobjects.

There are at most K^3 parameter choices for any of the fixed logical schemas.
Every non-UI head introduces only a fixed number of new constructor nodes over
its old parameter roots.

UI uses at most K^2 pairs. For a fixed source and term, a memoized structural
substitution visits each source DAG node once. At a binder x substitution stops;
at any other binder it checks the free-for condition. The inserted term is
shared. At most O(K) new nodes are constructed for that pair. Thus the complete
dictionary D(U) has O((K+1)^3) nodes, with a fixed polynomial construction time.
A slower repeated-scan implementation is equally adequate for B.

No newly generated universal formula becomes a new source for another UI
generation sweep. The enumeration domains remain those of the original U.

All retained axiom formulas belong to D(U), by the parameter analysis.
Induct forward through the retained proof:
- an MP conclusion is a direct subformula of its already present major;
- a GEN conclusion belongs to U by the separate GEN-chain lemma.
Hence every retained formula field belongs to D(U). Every nonvacuous UI
annotation is in U, and every vacuous annotation has become Z.

## Finite Horn closure and local modules

The archived ordinary-axiom corpus lemma translates these named axioms and
their exact substitution/free-variable checks into the original 49 Horn rules
using only the named source, target and their subobjects. It must be used at
its full unrestricted source interface. A bare UI-head pattern is insufficient.

Full finite-domain Horn closure over D(U) therefore derives the retained
refutation. This also follows from row induction using the paid axiom roots,
named MP and named GEN.

The closure is polynomial in the size of D(U): its predicate arities and rule
variable counts are fixed, so there are polynomially many ground atoms and
ground rule instances. Each new atom is stored with earlier proof references.

In a theorem-bank implementation, the one-time dictionary closure supplies
actual initial theorem proofs. Later named MP uses at most three named object
ports and two theorem imports. Named GEN uses at most two named object ports.
Their complete local wire is O(log(|D(U)|+2)), because the number of addresses
is constant. This avoids the logarithmic-cell/log-squared-bit mistake.

## Exact positive result and exact remaining gap

There is a deterministic polynomial supplied-proof procedure which, from an
ordinary Q refutation p, compacts labels, prunes to the first-False ancestors,
extracts its MP-minor pool U_p, and generates the polynomial dictionary D(U_p).
The finite closure derives False. All of these operations have bounded
syntactic prefix invariants and can be proved correct in B.

This is a concrete decomposition result. The unknown refutation is still an
input to the extraction of U_p. It does not provide a blank-search algorithm.

A sufficient remaining lemma is the existence of one fixed unary polynomial
generator m -> U_m such that B proves:

  for every ordinary refutation p, some m <= (|p|+2)^a
  admits an ordinary refutation, possibly different from p,
  all of whose retained MP-minor formulas belong to U_m,

for one fixed exponent a. It is enough that U_m is downward closed and
contains the fixed permanent objects. Generate D(U_m) as above and run its
finite closure. Its polynomial phase bound then follows without a large
local-width argument.

No efficient p-to-alternative-refutation extractor is required by the lemma.
The existential refutation may initially be very large; finite-domain closure
produces its own polynomial-size shared Horn proof once the pool is fixed.
The separate B-feasible shared-DAG-to-ordinary-Q simulation must be used if
an ordinary printed refutation is required.

This is a smaller coverage target than naming every original proof object or
every logical axiom instance. It does not yet prove unary minor-pool coverage.
It also does not price a physical binary machine or establish <=218 states.



## Version pin

This v2 supersedes MINOR-POOL-DECOMPOSITION.md, SHA256
A9E062BA36A133AB2393A0DA70900AB1D64D44990E5B66984B158EABE54346C3,
only to correct the label-code description and clarify that compaction is
optional. The minor-pool proof and open unary-coverage status are unchanged.