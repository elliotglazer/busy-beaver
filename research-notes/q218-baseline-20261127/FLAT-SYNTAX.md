# Flat native syntax for a possible Q218 construction

Status: superseded by DOMINANT-SYNTAX.md. These normalized constructors are
not a suitable direct replacement for the native library, because malformed
raw operands can normalize to truth and lose numerical dominance. The raw-child
construction repairs that defect. Retained here as research history only.

27 November 2026. This is a new syntax specification and a reference kernel,
not a new transition table or a completed B-internal consistency theorem.
The target remains ordinary Con(Q), with B = I-Delta0 + Omega1 and an explicit
flat history of a deterministic blank binary machine with at most 218 states.

## What this changes

The existing native formula coding recursively squares its children. Hence
logical depth is logarithmic in the binary length of a formula code. The new
coding below has linear-size constructors. It preserves the useful property
that a formula's own numeric code exceeds every variable label in it. Thus
the code can still name a fresh variable in the native gate constructions.

This addresses a proof-encoding obstruction. It does not address blank-search
coverage. Running these numeric codes through the old unary register engine
would still be too expensive: a value with n bits can require 2^n tape cells.
Any positive implementation of this specification needs binary strings on
tape or a separate bound that avoids those large values.

## Total decoder and canonical constructors

Let gamma(a) be the Elias gamma code of a+1. Its length is

    2 |a+1| - 1.

The formula wire is a prefix grammar with three-bit tags:

| Tag | Following fields | Formula |
| --- | --- | --- |
| 000 | none | truth |
| 001 | none | R(x_0,x_0) |
| 010 | two formula wires | implication |
| 011 | gamma(a), formula wire | universal quantification at a |
| 100 | gamma(a), gamma(b) | R(x_a,x_b) |
| 101 | gamma(a), gamma(b) | equality of x_a and x_b |

The two remaining tags are invalid. The whole wire must be consumed. A
malformed natural code denotes truth. This convention is explicit; malformed
codes do not become extra axioms or new contradictions.

Code 0 denotes truth and code 1 denotes R(x_0,x_0). All other canonical codes
are the integer whose binary expansion is 1 followed by the wire. Canonical
serialization collapses truth-implies-truth to truth and R(x_0,x_0) to its
special wire. The two original aliases I(0,0)=0 and R(0,0)=1 are retained.

For arbitrary natural inputs a,b, a constructor first decodes its formula
operands and then serializes the resulting formula. Thus implication obeys

    decode(I(a,b)) = decode(a) implies decode(b),

apart from the paid truth-implies-truth alias, whose equivalence is a fixed
logical theorem. Quantification and atomic constructors obey their exact
syntactic equations. Invalid raw operands normalize to truth before use.

## Freshness and disjointness

Every label in a valid wire occurs in a gamma field. If the field names a,
its bit length is at least |a|. The marker of the whole formula code c is
strictly above every bit in the wire, so a<c. Codes 0 and 1 satisfy the same
claim directly: 0 has no labels and 1 has only label 0. Invalid codes denote
truth, so have no labels. Consequently

    every label in decode(c) is less than c.

In particular, using c as a variable label in a formula decoded from c is
capture-free before other surrounding binders are introduced. Fresh temporary
arithmetic variables must still be chosen above all labels in the ordinary
translation; the coding lemma does not replace that requirement.

The atomic constructors also satisfy R(a,b)>a,b and E(a,b)>a,b. Their different
tags make them distinct. This includes a=b=0, where R(0,0)=1 and E(0,0)=55.
These are exactly the basic numerical freshness facts used by the old CADJ
gate's derived labels. Any additional guard of that gate remains mandatory.

## Size and bounded arithmetic

Write l(c)=|c|. Normalization never makes the formula wire longer than l(c)+3.
The following intentionally loose bounds hold for the reference constructors:

    |I(a,b)| <= |a|+|b|+10,
    |U(a,b)| <= |b|+2|a+1|+6,
    max(|R(a,b)|,|E(a,b)|) <= 2|a+1|+2|b+1|+2.

Parsing, label comparison, copying and serialization take polynomial time
in the input bit lengths. They admit bounded scan invariants and polynomial
workspace. B proves their totality through its usual conservative definitions
of polynomial-time functions. Every finite fixed constructor template has a
polynomial, in fact linear, output-length bound in its formula and label
inputs. Substituting a formula's numeric code as a label uses its existing
binary digits and introduces no exponential output-length increase.

For a concrete contrast, start at code 0 and apply U(0,-) k times. Its logical
depth is k and its code has exactly 4k+4 bits for k>=1. Thus this representation
does not force depth O(log |c|).

These facts allow polynomial-size native proof packets with unrestricted
formula depth. They do not themselves prove that ordinary Q refutations have
polynomial-size native translations. That direction needs the actual logical
interpretation and a size audit of its proof templates. A historical PRA
compiler is not enough without that audit.

The background bounded-arithmetic facts are in Buss, First-Order Proof Theory
of Arithmetic, sections 1.3.3-1.3.4:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf

## Machine obligations that remain

There is no transition table for this representation and no claimed state
count. Binary-tape implementations of the constructors, checker, and proof
store remain to be specified. The old 218-state unary source cannot simply
be relabeled to implement them.

Even with a B-certified polynomial-time checker, the deterministic blank
search needs an independent theorem. Under an ordinary flat-history coding,
Parikh bounds imply that every ordinary refutation p must force the particular
blank machine to accept within a fixed polynomial in |p|. That theorem is
not supplied by a polynomial-time checker, a fast individual proof encoding,
or numeric exhaustive enumeration. This note does not change that obligation.

The reference kernel flat_syntax.py includes an independent iterative parser,
checks all raw codes below 65536, checks randomized constructor equations and
freshness, and checks 128 successive quantifiers for linear length growth.
Those are implementation checks for this syntax, not verification of a TM or
of an internal consistency equivalence.
