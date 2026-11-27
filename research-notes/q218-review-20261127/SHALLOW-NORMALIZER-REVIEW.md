# Independent review: shallow UI annotations in ordinary Q proofs

2026-11-27. Additive review; v6 and CLAUSE-REVIEW-SNAPSHOT.json remain unchanged.

Accepted at conventional paper level: every supplied ordinary G proof for Q has
a B-provably polynomial transformation whose UI annotations are only zero,
a variable, successor of a variable, or addition/multiplication of two variables.
After protected global label compaction the label bound is 2n+O(1), for input
bit length n. Every original line has a designated output line with its exact
compacted conclusion. Refutations therefore still end in literal False.

This is an unconditional supplied-proof normalization theorem. It is not a
uniform blank-search completeness theorem, and it supplies no transition table
or state count.

## Exact sources

- shallow_ui_normal.py:
  bfaf712a69a41008b5c50ae7a04e6fac42ddc62efb4bd8204678a26209ecba43
- normalized_proof.py (imported parser/annotation/label helpers):
  5ce312ee3d0cf6543a98e0372dd250093f487a763d69079b908818a81db64c5c
- iterative ordinary_q_checker.py:
  bb7264fa5eecdbff776a3562681f5d28e7c67e80ac2f281754b985badda16da4
- original ordinary-q-flat-verifier.py:
  25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284

The last verifier is copied byte-for-byte as
ordinary-q-historical-verifier-reference.py for portable independent replay.
Its hash is asserted before import. The iterative checker is a separate
implementation of the same ordinary syntax, thirteen fixed heads and eleven
rules; it is not a new proof predicate. All generated positive test packets
were also accepted by the historical verifier with explicit sufficient resource
caps. A resource cap is never treated as logical rejection.

The accompanying SHALLOW-UI-NORMAL-FORM.md, including its literal 15-row stage,
was read in full. Its source pins are recorded in SHALLOW-REVIEW-SNAPSHOT.json.

## Proof and capture audit

Collect every original formula/annotation label plus 0,1,2,3 and rank them in
increasing order. Nonnegative labels make the four protected ranks unchanged.
The map is injective, preserving literal equality, free occurrence and capture.
This changes original labels in general: endpoint preservation is literal
relative to the compacted input, not relative to the original numerical names.

For U = forall x A and a nonshallow nonvacuous annotation t, start with
U -> A[h/x] using a globally fresh h. A fresh variable stands for each pending
term-tree node. At every stage every pending-variable occurrence arose from an
original free x occurrence. All other occurrences of the original syntax remain
unchanged, including subformulas blocked by a binder x.

If the pending node is internal, replace it with S(v), v+w or v*w using new
globally fresh child placeholders. No original binder can capture these.
For an original variable leaf y, the input FreeFor(t,x,A) condition excludes a
binder y above every active original x site. Thus this leaf replacement is
capture-free even when binders y occur elsewhere in A. The proof does not require
all original binders to have distinct labels. It also handles y=x and repeated
binders correctly.

Given the already proved U -> B at a stage, GEN on the fresh pending label v,
QK and the valid V instance U -> forall v U yield U -> forall v B.
The shallow UI step then yields U -> B[s/v] by ordinary K/S/MP composition.
There are no open assumptions or added trusted rules. Every complete stage has
the exact 15 ordinary rows specified in the source note. At completion B is
literally the compacted original substitution target. A vacuous instance can use
zero immediately; an already shallow instance is retained.

Each old MP/GEN reference is mapped to the final line of its earlier translated
block. Non-UI axioms and rules keep their compacted endpoints. The thirteen fixed
EQ/Q heads remain literally unchanged. GEN annotations are renamed consistently
with their displayed binders.

## Size and B formalization

An expanded term of s nodes uses one initial UI and 15s subsequent rows,
replacing one old row. Hence output rows are at most old_rows +
15 times the sum of original annotation tree sizes. A nonvacuous expansion
allocates exactly s fresh labels; the unused root in a vacuous nonshallow case
also fits the same upper bound. Protected input ranks and fresh labels together
are at most 2n+O(1).

At any stage the partial term has no more nodes than the original term.
Duplicating it at the original free x sites gives O((|A|+1)(s+1)) nodes, and each
printed logical template contains only a fixed number of copies of these
formulas. With O(log(n+2))-bit labels and line indices, O((n+2)^4) is a conservative
bound for the ordinary output packet. Explicit parsing, sorting, pending-node
traversal, substitution, row mapping and output printing have polynomial
computation histories. B can supply fixed smash capacities and verify these
bounded invariants. No term-value totality, cut elimination, or formal
consistency-transfer theorem is used.

## Independent checks

check_shallow_normalizer_independent.py uses its own recursive free-for test,
literal substitution and renaming reference on small test syntax. It checks
every emitted UI annotation and designated endpoint, line-order preservation,
and the exact linear row/fresh-label bounds. It replays the actual ordinary
field stream through both exact verifier implementations.

The receipt shallow-normalizer-independent.json records:
- 105 legal UI/MP/GEN cases, including huge original labels, repeated binders,
  inactive conflicting binders, y=x, vacuous instances and compound terms;
- 24 rejected capturing or malformed cases;
- 2,985 emitted rows, both as individual proofs and as one 420-row input with
  shared references;
- all thirteen rigid heads preserved.
The author's separate 1,050-binder stress test was also run successfully.
These tests support the source proof; they are not themselves a proof of the
unbounded normalization theorem.

## Remaining search obligation

The stock of annotations below M has 1+2M+2M^2 terms and is uniformly enumerable.
This removes arbitrary annotation acquisition from a candidate phase.
However, the new quantified shells contain the original A and partially
expanded t. The theorem does not put those formula roots in a unary-generated
dictionary, bound their Boolean search width/backdoor, or price a binary TM.
Those obligations remain open, and no old 218-state machine is recertified.
