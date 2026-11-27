# B bounds for the raw-child syntax

27 November 2026. This supplies the arithmetic graph details for
DOMINANT-SYNTAX.md. It concerns syntax functions, not truth, consistency,
blank-search coverage or an implemented Turing machine.

## An explicit polynomial bound

For natural operands a,b put

    k=|a|, A=2^k, C=2^|b|, r=|k+1|, R=2^r.

These are upper binary powers of supplied numbers, not an invocation of
unrestricted exponentiation. In the usual conservative binary-length
presentation of B their bounded graphs have witnesses satisfying

    A<=2(a+1), C<=2(b+1), R<=2(k+1).

The leading marker and gamma field of the raw pair have value

    prefix = R^2/2 + k+1.

For (a,b) different from (0,0), the exact pair equation is therefore

    P(a,b) = prefix*A*C + a*C + b.

Use P(0,0)=0 separately. Since a<A, b<C and prefix+1<=4(k+1)^2,

    P(a,b) < 16(k+1)^2(a+1)(b+1)
            <= 16(a+1)^3(b+1).

Every intermediate witness fits a fixed polynomial term in the numerical
operands. The graph is bounded, and B proves its totality and uniqueness
using the bounded upper-power graphs and multiplication. The four tagged
constructors inherit the bound 64(a+1)^3(b+1)+3. This is stronger information
than merely naming a polynomial-time implementation.

## Exact inverse and malformed inputs

For p=0 return (0,0). Otherwise remove the highest marker, count the initial
zeros z, and require a following one and at least 2z+1 bits in the residual
wire. Read z+1 bits beginning at that one. Their value minus one is k.
Require k bits remain for the first child; read them, followed by the entire
remaining second-child field. Each nonempty child field must begin with one.
Reject the duplicate nonzero wire for (0,0).

Each count is at most |p|. Every extracted field is at most p. A bounded scan
and division/remainder give a bounded graph with an explicit invalid flag.
The flag is essential: the pair is injective on generated values, not onto
all naturals. Substitution of the displayed pair equation proves that the
scan returns exactly (a,b) on P(a,b). Conversely a successful scan reconstructs
the original p from its fields. The leading-zero and duplicate-zero tests
exclude ambiguous encodings.

## Whole formula parsing

For positive c, split floor(c/4) and the residue. A failed pair scan denotes
truth; a successful atom uses the two raw labels; an implication or universal
node descends into its exact raw child fields. Code0 is truth, so there is no
recursive call at the I(0,0) alias.

The child fields are disjoint substrings of the parent representation.
Consequently a complete parse has O(|c|+1) nodes. Store a postorder table
with child positions, tag, and raw label fields. A loose bound of
O((|c|+1)^2) bits covers this table and its explicit stack. A fixed power of
(c+2)#(c+2) supplies all prefix-table bounds in B. The stopped parser has a
bounded scan invariant, and bounded induction verifies its syntax output.

At every generated nontruth constructor, every raw component is less than
the parent code. Atom labels therefore lie below their atom code; labels in
a formula child lie below that child by the table induction. Malformed input
has no labels. B thus proves the complete freshness statement, not only its
standard numerical examples.

The constructor/decoder equations are equations about syntax trees. No
uniform satisfaction predicate or reflection principle is used. The only
nonliteral decoded implication equation is the designated truth alias; its
logical equivalence has a fixed proof in any ordinary classical calculus.

## Review status

The separate Q reviewer checked the raw-child design and arithmetic equation
on paper. A separate JavaScript implementation passed the finite checks
reported in DOMINANT-SYNTAX.md. The Python implementation has two inverse
parsers with different implementations. None of this checks a physical
machine or discharges ordinary-Q to native proof completeness.

Background arithmetic conventions are those of Buss, First-Order Proof Theory
of Arithmetic, section1.3:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
