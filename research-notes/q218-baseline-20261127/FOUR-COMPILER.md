# A nonrecursive quantifier head for the flat Q calculus

27 November 2026. The Q reviewer checked the structural arguments below on
paper. This is a proposed replacement calculus and compiler, not a new
transition table. The finite primitive library now replays over the new codec;
see L99-REBIND.md and the exact branch bindings below. The full bounded compiler
and physical search remain open. No physical state count or blank-search
theorem is claimed.

## The old call bound cannot simply be reused

The retained pra-positive-vta-corollary.txt, section4(b), uses the weights

    U_h = 2*4^h - 1,       A_h = 6*4^h - 2.

Its same-binder/capture branch costs A_(h-1)+U_(h-1); its alpha branch costs
3U_h. It obtains at most6b^2 calls from the old quadratic-code inequality
2^h<=b, where b is code bit length. Flat syntax permits much greater depth.
That proof therefore supplies an exponential, not polynomial, call bound
in the new syntax depth. Sharing already produced packets does not fix the
number of distinct recursive calls.

## Proposed added head

Retain SYM and the other native CADJ heads. Add the ordinary logical schema

    Four(x,A): U(x,A) -> U(x,U(x,A)).

It is valid because x is not free in U(x,A). Thus adding it does not change
the ordinary first-order consistency strength of the calculus. Its literal
machine cost is open. The existing Self template only has Four as an
antecedent; that alone does not provide an instance of Four.

Use the raw-child constructors of DOMINANT-SYNTAX.md. All proof fragments are
stored in a global bank with backward row references. The target false code
remains1, SYM is retained, and no semantic truth assertion becomes a proof row.

## 1. Structural vacuity in one pass

For positive R-only native syntax c, construct Vac(c,z), with endpoint

    c -> U(z,c),

when z is not free in c. The inputs use the same protected F=1 convention as
the retained positive frontend. Atomic membership uses native MemVac, whose
distinct-label guard is exactly the free-variable condition. F uses the
fixed explosion theorem. At implication, use the two child vacuity proofs
and fixed Boolean/modal templates. At U(x,A), use Four if x=z. Otherwise
lift Vac(A,z) through U(x,-) and commute the two quantifiers.

For completeness, the Boolean closure can be derived without any recursive
alpha call. Write Box for U(z,-). From A->Box A, contraposition and QMap give
Box not Box A -> Box not A. H1 is Diamond Box A -> A. Its contrapositive and
double-negation elimination give not A -> Box not Box A. Composition gives
not A -> Box not A. Combining that theorem with B->Box B and the fixed
tautologies not A -> (A->B) and B -> (A->B) gives

    (A->B) -> Box(A->B).

Each QMap generalizes an already closed implication theorem. It does not
generalize under an assumed A or not A. There is one recursive call per
child occurrence, hence O(N) local calls for an N-node input.

## 2. Legal variable substitution in one pass

Use the source's literal free-for substitution predicate. Do not request
automatic alpha repair in this operation. Construct both closed theorems

    E(y,x) -> (c -> c[y/x]),
    E(y,x) -> (c[y/x] -> c).

At an atom use both coordinate congruences and SYM. F is unchanged.
Implication combines the two directions with antecedent contravariance.
At U(z,A), stop with identity if z=x or x is absent from A. In every other
accepted branch the source free-for test gives z!=x,y. The conditional child
theorem can then be lifted through U(z,-), since primitive EqVac gives
E(y,x)->U(z,E(y,x)). All GEN operations act on the closed conditional theorem.

Both directions are returned together and share the same child calls. This
uses O(N) local calls and introduces no new bound variable or recursive
capture-repair branch. The x=y case is identity from the start.

## 3. Literal UI

Let d be the exact accepted substitution output. If x!=y, x is absent from
d. Combine the forward theorem from section2 with Vac(d,x) and the existing
finite nativeSpecializationQuantifiedInputs template, exactly as the old
UIRaw proof does. The endpoint is

    U(x,c) -> d.

If x=y, use Four(x,c) with the existing Self(x,c) template. In particular
the proof never calls Vac(c,x) when x is free in c. This layer makes a fixed
number of O(N) passes.

## 4. Fresh alpha conversion

Choose y distinct from x and absent from every label of c. Put d=c[y/x].
Section3 gives U(x,c)->d. QMap at y and Vac(U(x,c),y) give

    U(x,c) -> U(y,d).

For the converse, substituting x for y in d is free-for and recovers c
literally. New free y occurrences are exactly the formerly free x positions;
none lies under an inner x binder, since the forward substitution stopped
at every such binder. Apply UI(d,y,x), then QMap at x and Vac(U(y,d),x).
The required latter vacuity holds because d has no free x. The result is

    U(y,d) -> U(x,c).

This restricted fresh-alpha operation suffices for normalization. It does
not claim a literal inverse for arbitrary capture-repair substitution.

## 5. Alpha comparison and the remaining compiler

Normalize binders to H0+depth, with H0 above every input label. The current
body then has no occurrence of its chosen fresh binder. Apply section4 at
each quantified node. Normalization preserves the original constructor
shape. There are at most N nodes, and each local alpha operation visits at
most N nodes, giving O(N^2) calls with global proof-bank references.
The largest fresh ordinary label is H0+N, so its bit length is bounded by
the original label width plus O(log N).

The usual binding-incidence comparison gives identical normalized syntax
for alpha-equivalent inputs with the same literal free labels. Composing
the two paid normalization proofs then gives the desired implication in
each direction. No alpha equivalence is installed as a new primitive rule.

This makes the helper hierarchy acyclic:

    fixed templates -> Vac and legal substitution -> UI -> fresh alpha -> Norm.

It avoids the old U_h/A_h mutual recurrence. Rechecking the finite templates
with the new raw pair remains an explicit requirement. Their numeric order
guards must use the proved dominance facts, and their gate disequalities
must retain the original literal label meanings. The finite templates used
include the classical Boolean maps, conditional lifting, commutation,
distribution, Self and nativeSpecializationQuantifiedInputs.

After that binding, the functional ordinary-Q compiler still needs the
closed-bank and fixed-schema reconstruction in CLOSED-BANK.md. Its growing
domain conjunctions must not be handed to an exponential truth-table
generator. No old PRA majorant is asserted to be a B resource bound here.

## Completion boundary

The additional head buys a simpler proof compiler at an unpriced machine
cost. It supplies neither a literal binary implementation nor the required
deterministic search coverage. An ordinary Q refutation must still force
some accepting flat run within a fixed polynomial in its bit length.
Those conditions, and the <=218-state limit, remain open.

Retained source:
C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/integration/pra-proof-translation-technique-review/pra-positive-vta-corollary.txt

## Explicit size consequence of the helper hierarchy

This consequence is conditional on completing the finite-template binding above;
it is not a completed ordinary-Q translation theorem.

Let n be the total explicit bit length of one input formula and its supplied
labels. With prior closed proofs available by row reference, Vac and bundled
TrF/TrR use O(n) structural calls. UI uses a constant number of those traversals.
Fresh alpha uses two UI traversals and two Vac traversals. A normalization pass
makes at most n alpha calls on formulas of unchanged tree shape, hence O(n^2)
helper calls in total. Unlike the old VTA recurrence, this bound does not use a
coding inequality relating depth to numeric bit length.

Every instantiated fixed template has O(n) formula nodes. Each label has O(n)
bits after choosing fresh labels above the original maximum by adding a
polynomial in n. The raw prefix codec therefore gives O(n^2) bits per emitted
formula, conservatively including repeated labels and length prefixes. A fixed
finite template expansion per helper call yields O(n^2) rows and O(n^4) bits for
the resulting shared proof bank. These are uniform asymptotic bounds with fixed
library-dependent constants, not measured row counts.

For a B proof of totality, an implementation must expose its bounded loops and
its row-validity invariant. A fixed polynomial bound on its bit operations lets
one bound the entire construction trace by a fixed iterate of Omega_1 applied
to the input. B can then construct that particular trace by bounded induction.
This does not license an appeal to an unspecified polynomial-time oracle.
The ordinary functional interpretation, finite guard checker, and physical
blank-search program are separate consumers and are not certified by this
helper-size calculation.

## Bindings to the replayed L99 endpoints

The merged finite library replay now passes99 templates and6123 rows, including
all saved guards. These exact endpoint bindings replace the earlier abstract
finite-template obligation for the helper hierarchy:

- Vac(I(A,B),z): GEN_z the child Vac(A,z), then apply
  implicationVacuityQuantifiedAntecedent(z,A,B) and the child Vac(B,z).
- Vac(Q_x A,z), x distinct from z: GEN_x Vac(A,z), then
  quantifierVacuityQuantifiedInput(x,z,A). The equal-binder case uses Four.
- Tr across Q_z: GEN_z the closed child conditional, then
  primitiveEqualityForallLift(x,y,z,A,A'). Its two explicit label inequalities
  are exactly the legal-substitution branch conditions z!=x and z!=y.
- UI for x!=y: exchange TrF's antecedents to c->(E(y,x)->d), GEN_x that theorem,
  GEN_x Vac(d,x), then nativeSpecializationQuantifiedInputs(x,y,c,d).
- Fresh Alpha forward: GEN_x Vac(c,y), GEN_y UI(c,x,y), then
  nativeAlphaLiftQuantifiedInputs(x,y,c,d). Reverse uses the same template with
  x,y,c,d swapped and the legal inverse substitution already proved above.

Atomic and falsity cases use primitiveMembershipVacuity, falsityVacuity,
rAtomFirst/Second/DiagonalForward/Reverse, and conditionalIdentity. Implication
substitution uses conditionalImplicationForward/Reverse with the antecedent
direction reversed. All these are among the replayed99 templates. The identity
UI branch uses the newly proposed Four head and the replayed
universalSelfInstanceFromVacuity. The new Four head is still a proposed
additional primitive, not something supplied by the L99 replay.

This identifies finite proof recipes. It does not assert a completed bounded
scheduler or a physical machine. See L99-REBIND.md for the exact replay scope.
