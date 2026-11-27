# Observing any membership atom

19 November 2026. A proposed command-level simplification, not a qualified
literal machine. It preserves the target metatheory ZF. No PA-level transfer
is claimed.

Pinned NumericSemantics.lean in jamesyc/BusyBeaver commit
8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0 defines:

    impCode(a,b) = 4*cantor(a,b)
    memCode(a,b) = 4*cantor(a,b)+1
    allCode(i,a) = 4*cantor(a,i)+2
    eqCode(a,b)  = 4*cantor(a,b)+3.

Therefore an oddness observer would be wrong: it includes equality atoms,
and reflexive equalities are theorems. The narrower class n=1 modulo4
consists exactly of membership atoms. Every natural in that class is
memCode(a,b) for the natural pair obtained by Cantor decoding.

## Internal consistency comparison

Let C be the unchanged numerical ZF207 calculus. The existing ZF-internal
comparison relates C deriving1 to ordinary first-order inconsistency of ZF.
There is also the following comparison, within ZF:

    exists a,b, C proves memCode(a,b)  iff  not Con(ZF).

For the right-to-left direction, use the existing comparison to obtain a
C derivation of1, and the literal identity1=memCode(0,0).

For the left-to-right direction, reason inside ZF and suppose Con(ZF).
The countable first-order completeness theorem supplies a coded, nonempty
set model M of the ordinary axioms of ZF. The previously accepted numerical
calculus soundness proof says that each C theorem holds in M under every
assignment of its variable indices. A theorem memCode(a,b) would therefore
hold under the constant assignment sending every index to one chosen member
m of the domain. It would imply m is a member of m in M. Foundation in M
excludes that. This contradiction proves not Con(ZF).

The model is a set-sized coded structure constructed by syntactic
completeness. This argument does not presume a transitive model, an external
standard model, or an arithmetic truth predicate available in a weak
arithmetic. Both occurrences of 'every assignment' and nonemptiness of the
domain are essential. A theorem merely valid under a specially constrained
assignment would not justify this observer.

## Effect on the conditional Shift compiler

Replace its exact-goal guard by the condition cache=1 modulo4, before the
conditional top transfer and stack pop. The soundness annotation still
extracts a finite C derivation of the observed cache. The comparison above
then gives ordinary ZF inconsistency internally in ZF.

N and P from conditional-shift-compiler.md remain exact. Their observed
scaffold entries are implication codes, which are0 modulo4, or universal
codes, which are2 modulo4. The saved arbitrary top enters cache only after
the last guard. O=N;S can now halt on any input top congruent1 modulo4;
otherwise it still preserves top and pops the underlying stack. This is
acceptable under the compiler's endpoint-or-halt invariant. The axiom heads
and gates never belong to the observed class, so their cleanup is unaffected.
The MP compiler may halt when an earlier proved premise or consequent is a
membership atom, which already implies the required inconsistency. The
GEN compiler remains valid, and appending O observes a compiled goal1.

Consequently the same finite proof-word construction supplies completeness
for ordinary inconsistency. It need not preserve buildability of every
non-goal conclusion without early halting, and that stronger claim is not
made here.

Literal source implementation, full runtime contracts, and a sound blank
initialization remain mandatory. The known cold bootstrap can expose a
spurious code1 before a valid annotated frame; replacing the observer does
not by itself repair that defect. No state reduction is asserted.
