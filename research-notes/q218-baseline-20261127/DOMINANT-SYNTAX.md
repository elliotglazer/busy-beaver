# A raw-child repair for flat native syntax

27 November 2026. This supersedes the constructor proposal in FLAT-SYNTAX.md.
Its syntax tests do not establish a Turing machine or the required ordinary
consistency equivalence. The Q218 state and B-internal search goals remain open.

## Why normalization was insufficient

The first kernel decoded malformed operands to truth before making a new
constructor. Although that preserves formula-label freshness, it may give
I(a,b)<a for a large malformed a. Existing native logical templates can use
I(a,b)>=a,b to discharge rho8's numerical order guard. A replacement must
preserve the raw operands, not merely their decoded meanings.

## Pair and constructors

Write bin(0) for the empty word and bin(a) for the usual leading-one binary
word when a>0. Let gamma(k) be the Elias gamma encoding of k+1. Define

    P(0,0) = 0,
    P(a,b) = the binary integer 1 gamma(|a|) bin(a) bin(b), otherwise.

Decode by removing the first marker, reading gamma to obtain |a|, reading
exactly that many bits for a, and taking the remainder for b. Reject leading
zeros in either nonempty value field. Reject the nonspecial wire for (0,0).
The pair is injective, but is not claimed to map onto every natural number.

Use the original four residue tags and reversed quantifier arguments:

    I(a,b)=4P(a,b),       R(a,b)=4P(a,b)+1,
    U(x,A)=4P(A,x)+2,     E(a,b)=4P(a,b)+3.

Code 0 denotes truth. For positive c, unpair floor(c/4); if that fails, c
denotes truth. Otherwise use the residue to decode an implication, relation
atom, universal quantifier, or equality atom. Composite formula children
are strictly below c, so this is total finite syntax recursion. No operand
normalization is performed when making a constructor.

Thus decode(I(a,b)) is the implication of the two decoded operands, with
the sole structural exception I(0,0)=0. That exception has the fixed logical
equivalence truth iff truth-implies-truth. R(0,0)=1 is retained exactly.
Malformed raw operands can occur inside canonical compounds and still have
their explicitly defined truth meaning. Invalid raw input is not a new axiom.

## Dominance, freshness, and cost

Apart from P(0,0), the marker is above both operand fields. Consequently
P(a,b)>a,b for every nonzero pair. The four constructors dominate both inputs;
all their components are strictly smaller except the truth alias. R and E
are distinct and exceed both variable labels, including at (0,0). Structural
induction gives

    every variable label in decode(c) is less than c.

With k=|a| and l=|b|, a nonspecial constructor has exactly

    k+l+2|k+1|+2

bits. The same expression bounds the special cases. There is one copy of
each raw child, plus a logarithmic length field. Parsing, construction and
comparison are polynomial-time binary operations, with fixed smash bounds
available in B. This is different from interleaving every bit of a child
with a zero, which would double its length at each unary constructor.

For repeated U(0,-) starting at truth, the first lengths are

| Logical depth | Code bits |
| --- | --- |
| 1 | 2 |
| 2 | 8 |
| 4 | 30 |
| 8 | 86 |
| 16 | 224 |
| 32 | 542 |
| 64 | 1266 |
| 128 | 2864 |

In general the recurrence adds only O(log current length) bits per layer.
In particular a quadratic bound in depth follows by elementary induction.
This removes the forced logarithmic logical depth of recursive quadratic
Cantor coding while preserving the numerical dominance needed by templates.

The Python reference has two independent pair decoders, one using substrings
and one using masks and shifts. A separate JavaScript implementation checked
65536 pair instances, 262144 constructor instances, freshness for all raw
codes below65536 and depth chains through128, with no failures. Those checks
support the finite implementation, not a full internal consistency theorem.

## Outstanding work

The old proof template library must be homomorphically rechecked with P and
the new packet coding. Its logical constructor terms remain available, but
the old literal arithmetic equations are not unchanged. In particular no
old table, old packet hash or old native proof predicate is silently reused.

Ordinary-Q to native proof compilation also needs polynomial row counts.
Replacing numeral encodings does not remove whole-derivation copying,
truth-table enumeration over growing guards, or exponential internal list
codes. Closed proof-bank references and flat arrays are a proposed repair,
not yet a completed bound for every library helper.

Finally, binary tape storage and polynomial-phase existential refutation
coverage remain necessary. No accepting-time bound, state count or B-qualified
literal machine follows from this syntax construction.
