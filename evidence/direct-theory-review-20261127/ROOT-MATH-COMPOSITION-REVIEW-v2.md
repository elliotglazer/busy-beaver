# Review of the PRA and Z proof compositions

27 November 2026. This extends ROOT-REVIEW-v1.md. Exact source versions are
in SOURCE-PINS-v2.json. Earlier reviews retain their original scope.

## Result reviewed

At paper level I accept the two arguments that PRA proves the nonhalting of
the indicated literal table equivalent to ordinary syntactic consistency:
the PRA10832 construction for first-order PRA, and the Z9677 construction for
Zermelo set theory with Foundation, full Separation, no Choice or Replacement.
The accepted reasoning is in PRA's PROOF.md plus ROM-PROOF.md and Z's PROOF.md.
The final release's TeX/PDF, inventory and hashes still need to be bound
together. This review is not a Lean verification or a claim of competitive
state counts.

## Ordinary proofs and finite certificates

Both constructions keep unrestricted first-order intermediate formulas.
The object languages and axiom schemas are specified explicitly. PRA
uses all finite primitive-recursive function descriptions and parameterized
quantifier-free induction. Z allows arbitrary formulas in Separation.

At an auxiliary certificate node the proof only asserts its graph meaning
on typed inputs. All theorem-producing axioms supply the needed guards.
MP gets well-formed implication arguments from its already proved major
premise, and GEN preserves formation. This prevents unguarded auxiliary
clauses from becoming unproved typing assumptions.

The proof maps use finite syntactic operations, never semantic evaluation
of arbitrary PRA functions or truth for the set universe. The PRA argument
pays for changing free contexts in a shared proof by unfolding it when
necessary. The Z argument pays for open versus universally closed axiom
instances explicitly. All such duplication is primitive recursive; no
polynomial bound or cut-elimination theorem is assumed.

## Complete deterministic search

The ROM interpreter works top down on a list of pending judgments. A rule
request supplies all of its parameter trees. Prefix freeness makes head
comparison exact, and the ordered premises replace exactly that one goal.
Empty pending goals are therefore equivalent to a complete finite
certificate, with unused input harmless.

The fair enumeration here is the empty word followed by all finite binary
words in increasing length and little-endian value. The rank is
2^length - 1 + value. This differs from the first PRA compiler's
positive-integer convention and the final manuscripts account for it.

Termination of every earlier trial has an explicit primitive-recursive
bound. In the PRA ROM proof, parsed parameter bits are taken directly from
the candidate input, so their total is at most its length L. Fixed template
multiplicity bounds all emitted data. The displayed M(L), T(L) and U(L)
then bound intermediate stores, stack instructions and physical steps.
The constants include the ROM, fixed graph and setup costs. Z uses the
same finite-loop argument with its own fixed image. Thus fairness is
strengthened to a construction of the entire preceding run, as required
for a literal flat-history witness.

## Physical runs and reverse extraction

The four-symbol frame has a blank guard immediately before its first
delimiter and blanks after its last delimiter. Arbitrary garbage farther
left is explicitly allowed. The return scan stops at that guard and
cannot inspect the loader's leftover unary counter. The binary macro
preserves this frame and takes positive length.

PRA can concatenate every physical successor and encode all of them in
a flat history. Conversely a supplied flat history ending at halt is
compared to the simulated source one instruction at a time. Every
instruction consumes at least one physical step, so at most T+1 such
instructions suffice to detect a contradiction with an alleged T-step
halt unless source acceptance occurs. The accepted candidate then
supplies a finite certificate and an ordinary refutation.

The invariants are primitive-recursive predicates of explicit arrays,
stores, positions and partial proof objects. Their bounded conjunctions
are quantifier-free formulas in PRA's primitive-recursive language.
Consequently the induction used is available in the stated base. No
consistency or soundness assumption for the target theories remains
in either implication.

## Computational premises reproduced

I reproduced each generator in a separate directory from byte-copied,
pinned inputs, rather than accepting only the authors' console receipts.
The final table hashes matched exactly.

- PRA: 10,832 states; 38,624 binary cases; 1,045 finite stack cases;
  exact 2,394,239-step blank initialization.
- Z: 9,677 states; 35,936 binary cases; 945 finite stack cases;
  exact 1,077,965-step blank initialization; all 46 ROM records;
  a synthetic blank run and the flat-history corruption controls.

The independent Python parser also checked both serialized tables and
rejected five malformed-table variants per table. These checks have their
stated finite scope. The arbitrary-stack and ordinary-consistency
arguments above are the unbounded mathematical part.

The requested explicit local-read-window check and corrupted macro/quotient
controls strengthen the finite-checker record. The existing compiler
source already establishes that local read bound. These controls should
be included before final release, without calling their previous absence
a demonstrated semantic counterexample.

## Remaining publication work

The final assembled manuscript, claims ledger, findings, reproduction
commands and exact inputs must be frozen together and published as a
tagged Protocol_A tracked-author-verification release. Root's independent
review is additional evidence at the scope stated here. EFA's new direct
table has been reproduced but its internal proof is still under review.
No Q machine or Q search-coverage claim is accepted by this report.
