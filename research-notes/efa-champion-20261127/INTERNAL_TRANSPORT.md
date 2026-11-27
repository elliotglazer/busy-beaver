# Proposed EFA-internal transport: exact direction and resource bound

Date: 2026-11-27. Author: EFA lane. Status: paper argument for review, not an implemented ordinary-proof printer and not a completed two-way calibration.

## Target and orientation

Let E be the frozen EFA1 of evidence/theory-efa1.json: ordinary classical first-order Hilbert proofs with the nine arithmetic axioms for 0,S,+,*,binary power,<,equality and induction for all bounded formulas of that language, with parameters. Proofs may use arbitrary unbounded intermediate formulas. There is no cut-rank restriction.

Let C be the exact current EFA303 numerical Horn calculus, including numerical zero, dummy 2, falsity bridge 7324 and target 1. Its equation interpretation has atoms Z=0,S=1,L=5,R=9,ADD=13,SUB=17,EXP=21,J=25; unused atomic codes denote zero. Composite term codes are C(a,b)=4 pair(a,b), SUM(a,b)=4 pair(a,b)+2, P(a,b)=4 pair(a,b)+3. Term zero is handled before decoding C(0,0)=0.

The proposed direction is

    EFA |- Ref_C -> Ref_E,
    equivalently EFA |- Con(E) -> Con(C).

Combined with an internal, literal-history-to-C-proof extraction, this would give EFA |- Con(E) -> Nonhalt(EFA303). It does NOT give EFA |- Nonhalt(EFA303) -> Con(E).

## 1. Never evaluate a variable-depth function description

A raw description a is compiled into ordinary bounded syntax G_a(x,y), a majorant term B_a(x), and ordinary E-proofs of totality, uniqueness, bound and monotonicity of B_a. B_a itself may contain many nested exponentiation symbols. Printing that term does not assert that a universal evaluator for all a is total.

Fix the base-language abbreviation E(t)=2^t, and Pi(a,b)=(a+b+1)^2+b. Every graph and proof uses the original binary-power presentation after expanding E. The majorant of a composition is the syntax B_f[B_g(x)/x]; it is not the numerical value of that expression.

The finite library consists of ordinary E-proofs of ordered-semiring arithmetic, bounded division, Cantor pairing/projections, and binary digit append. The construction in represented-bounded-sum-source-proof.txt gives their arithmetic uses and bounded-induction formulas; binary-power-expansion-source-proof.txt supplies the cited earlier arithmetic and digit arguments. The only inductions introduced below are bounded instances in the exact frozen language. Internal verification of the generated proof is syntactic; it does not use truth for arbitrary E-formulas.

## 2. Explicit graph recipes

For basic atoms:

- Z: y=0, bound 0.
- S: y=Sx, bound x+1.
- J25: y=x, bound x.
- EXP21: y=2^x, bound 2^x.
- L,R: the unique bounded coordinates of internal Cantor pairing, bound x.
- ADD13: decode x=pair(a,b), output a+b, bound 2x.
- SUB17: decode x=pair(a,b), output proper difference, bound x.
- Other atomic codes: same graph as Z.

All decoded coordinates are bounded by x.

Given represented f,g:

    B_C(x) = B_f(B_g(x))
    G_C(x,y) =
      y<=B_C(x) AND exists v<=B_g(x) (G_g(x,v) AND G_f(v,y)).

    B_P(x) = Pi(B_f(x),B_g(x))
    G_P(x,y) =
      y<=B_P(x) AND exists u<=B_f(x) exists v<=B_g(x)
        (G_f(x,u) AND G_g(x,v) AND Pair(u,v,y)).

For SUM(f,h), at decoded input pair(n,x), put

    A=B_f(x), Q=Pi(n,x), D=B_h(Q),
    T=A+nD, m=T+1, B=2^m, R=2^(m(n+1)).

A trace C<R has digits u_0,...,u_n in radix 2^m, starts with G_f(x,u_0), and for each i<n has bounded witnesses p<=Q,z<=D satisfying Pair(i,x,p),G_h(p,z),u_(i+1)=u_i+z. Every digit is bounded by A+iD. The output y is its last digit. Prefix and Dig are the exact bounded formulas in evidence/represented-bounded-sum-source-proof.txt, sections 4-8.

    B_SUM(t) = B_f(t) + t B_h(Pi(t,t)).

The fixed totality template uses bounded induction on j in

    j<=n -> exists C<R Prefix(n,x,j,C).

The cross-radix uniqueness template uses bounded induction on i and compares two existing traces with potentially different n and radices. This is essential: a proof that only compares codes having the same radix is insufficient for the successor equation.

For any of these finite graph definitions, a term containing defined functions gets a bounded graph by adjoining bounded value variables. Majorants are composed syntactically. All bound variables are renamed fresh above the largest variable label already present.

## 3. Translate equation derivations directly

Do not first pass through a Henkin model or expand an unbounded semantic assertion into a truth definition.

Translate a= b, meaning whole-function equality, to the ordinary E-formula

    forall x forall u<=B_a(x) forall v<=B_b(x)
      ((G_a(x,u) AND G_b(x,v)) -> u=v).

Keep ordinary proofs of the totality and uniqueness statements alongside this formula. Each of the nineteen Horn rows has a fixed proof template:

- composition, identity and zero: unique-value graph substitution;
- projection and pair extensionality: the proved internal Cantor laws;
- SUM equations: the totality and cross-radix uniqueness templates above;
- addition, proper difference and EXP equations: their defining proofs;
- common-origin equality and composition congruences: ordinary equality reasoning with total unique graphs;
- row 19: bounded induction in the graph translation of f(pair(n,x))=g(pair(n,x)), with x retained as a parameter.

The row-19 step has the exact intermediates
f(pair(Sn,x)) = w(pair(n,pair(f(pair(n,x)),x)))
and
w(pair(n,pair(g(pair(n,x)),x))) = g(pair(Sn,x)).
The bounded induction hypothesis equates the two arguments. Pair surjectivity then gives equality at every input. No induction on an unbounded truth predicate is used.

Residual-Horn extraction is syntactic. A positive implication in a derivation is a residual of an original clause; MP either consumes its next equality antecedent, or is the degenerate zero implication which only produces zero. Equality codes have residue 3 mod 4 and cannot be positive implications. Dummy 2 is not an implication. The bridge is the only clause ending in false 1. A list of line references can be retained; duplicated subproof trees need not be expanded.

The input target-1 proof therefore supplies a finite Horn proof of Z=C(S,Z). Translate its rows and evaluate the resulting whole-function equality at x=0 using the two already-printed basic graph proofs. This gives 0=S0, contradicting the fixed successor-nonzero axiom. The output is an ordinary EFA1 falsum proof.

## 4. Size recurrence: fixed height, not fixed term depth

Use a flat token-list encoding of ordinary formulas and proofs with binary variable labels and line references. Let n be the numerical input proof code. For a deliberately coarse bound, parsing and extracting all raw descriptions and Horn rows may be bounded by m <= 2^(n+1). This permits tree expansion if a chosen input coding needs it; a DAG/list implementation is smaller.

Let K>=4 be a fixed integer exceeding the number of tokens, holes, substitutions and occurrences in every fixed graph/proof template, including the fixed arithmetic library. K depends only on the finite implementation, not on n, quantifier depth, term depth, or numerical values denoted by terms. Let S_k bound the fully printed syntax plus already-produced proof text after k nodes. Even if all earlier proof texts are recopied, a coarse uniform recurrence is

    S_0 <= K(n+1)
    S_(k+1) <= K(S_k+1)^K.

The recurrence is justified because every new template has a constant number of holes; substitution copies a finite string at most its current number of occurrences; composition of majorants multiplies string sizes, and each template nests only a fixed number of such substitutions. SUM introduces a constant number of bounded quantifiers, graph occurrences, arithmetic terms and induction instances. These are polynomial operations on the already-printed strings. No operation computes an exponential TERM'S VALUE.

Put A=K+1. Since S+1<=2S for S>=1,

    log_2 S_(k+1) <= A(log_2 S_k + A),
    log_2 S_m <= A^(m+1)(log_2(K(n+1))+A).

Thus S_m is bounded by a fixed triple exponential in a polynomial of n, even with m<=2^(n+1). Flat proof encoding adds one exponential. For E_0(x)=x, E_(j+1)(x)=2^(E_j(x)), a convenient coarse bound is

    output_code, total printing time <= E_5((K+n+4)^(K+4)).

The subscript 5 is fixed. This bound remains elementary when raw terms have arbitrary EXP/SUM nesting. EFA can prove its totality and can verify the local printer invariants by bounded induction once the finite proof templates and printer have been fixed and checked.

This is an explicit bound SCHEME in the finite library constant K. A concrete numerical K has not been certified: no complete Hilbert proof-template library or printer has yet been emitted. Therefore this note is a proposed paper proof of the one-way internal transport, not a computational certificate or a claim that an actual ordinary output proof has been checked.

## 5. Ordinary unary/binary exponentiation presentations

Binary power and unary E(x)=2^x must not be silently conflated. The reverse graph construction above uses the frozen binary-power axioms throughout, with E as an abbreviation. Conversely, a unary EFA presentation can add binary power by the bounded radix-trace graph in binary-power-expansion-source-proof.txt, keeping the explicit bound a^n<=2^(an), including 0^0=1. A finite syntactic graph translation gives the proof-predicate comparison; merely stating standard-model equality is not that comparison.

No complete ordinary proof-printer for this presentation change is included yet. It must be included in the finite library before the displayed numerical K or an internal equivalence between a different “ordinary EFA” predicate is certified.

## 6. The other direction is not supplied

The saved forward comparison constructs a Boolean quotient, a proper ultrafilter and a model of every EFA induction instance. It yields the external implication Ref_E -> Ref_C. It does not give an elementary printer transforming an arbitrary ordinary E-proof into a C-proof.

A translation of bounded formulas into characteristic functions is insufficient: an unrestricted ordinary proof can contain cuts and quantifier rules on formulas of arbitrary unbounded quantifier depth. General cut elimination with a tower whose height is the input cut rank is not an elementary bound. Fixing the rank externally only gives a family of elementary transformations, not the required single EFA-provably total transformation.

No impossibility theorem for the desired reverse implication is claimed. A different proof translation may avoid cut elimination or preserve suitable compressed mathematical structure. But “compressed” here cannot mean changing the final machine-history predicate: any halting certificate must remain a flat literal tape history.

## 7. Machine-facing limits

A literal halting history can plausibly be parsed into source commands and raw derivation references with an elementary bound in that history's own code: all tape lengths and unary register values read from it are bounded by its printed size. The complete EFA303 runtime contracts and positive durations provide the interfaces. A finished internal proof must still print this parser and its proof of correctness; an external all-run simulation is not automatically an EFA theorem.

For C-proof -> halting history, the saved scheduler constructs a candidate index by nested Cantor pairing and then traverses all earlier candidates without resetting the persistent store. The candidate index alone has a fixed-height elementary bound in a supplied command word, but a bound for the complete preceding literal run must also be supplied. “Eventually reaches the candidate” from external finite induction does not establish the needed elementary bound.

The complete EFA-internal equivalence remains OPEN on two fronts: ordinary E-proof -> C-proof, and the quantitative literal-run realization of a supplied C-proof. EFA303 remains the reproduced 303-state external-equivalence baseline.
