# Proof and full-history codes for the EFA303 resource note

This note fixes one concrete flat coding for the auxiliary proof predicates. It does not change either frozen calculus. The copied Meaning.lean is SHA256 7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe. Its EFA1 namespace is top-level and closes the ordinary proof system used here. The copied file is a definition reference, not a claim that a new Lean theorem was checked.

## Common word and integer conventions

A finite bit word w has numerical code 2^length(w)+binary_value(w), with bits in written MSB-first order. Decode by removing the leading1 of a positive code. Code0 is invalid. For an integer n>=0, let gamma(n) be 1^ell, then0, then the ell-bit MSB-first expansion of n+1, where ell is its positive bitlength. Every decoded integer field is less than its containing word code. Finite lists begin with gamma(length) and have exactly that many records, with no trailing bits.

All checks below are bounded algorithms on those printed strings. No raw elementary-function description is evaluated.

## Exact raw proof predicate C

A proof is a nonempty list of lines. Every line begins with gamma(tag), gamma(conclusion). Tags and remaining fields are:

- 0: no fields; conclusion must be0.
- 1: no fields; conclusion must be2.
- 2: gamma(i), gamma(a), gamma(b), gamma(c); i<19 and conclusion is exactly the ith current emitted axiom F_i(a,b,c), in the order printed in inputs/current-ax-command-compiler-source-proof.txt, section3.
- 3: no fields; conclusion must be7324.
- 4: gamma(j), gamma(k), with both indices strictly smaller than the current line index. If line j concludes u, line k must conclude 4pair(u,conclusion). Thus the two earlier actual proofs are the antecedent and implication.

The final conclusion must be1. Each F_i uses a fixed finite tree of addition, multiplication and Cantor pairing; it is a numerical syntactic formula constructor, not an interpreted object-language function. Comparing its computed code with the printed conclusion is elementary. The Cantor pair is (a+b)(a+b+1)/2+b, with its exact integral division.

This checker corresponds to the frozen zero, dummy, axiom-membership, bridge and MP constructors. In one direction traverse a finite inductive derivation and output its nodes in postorder. In the other, expand references to earlier records. A list of m lines unrolls to at most 2^(m+1) tree nodes because only MP has two children. Conversely a tree gives a list with at most its number of nodes. Labels and finite membership indices are copied. Both recodings are elementary and EFA verifies their local invariants by bounded induction.

For a valid numerical proof code p, its line count and every printed field are at most p. This is the only deliberately coarse input-size convention used in RESOURCE-BOUND.md. The estimates there are not estimates polynomial in the bitlength of p.

## Exact ordinary proof predicate E

Use the same list framing, with each ordinary line printing its output formula and all constructor arguments. Formula and term syntax is in prefix order. Give term constructors zero,var,succ,add,mul,pow tags0..5, and formula constructors falsum,eq,lt,imp,all tags0..4. Each tag and variable label is gamma-encoded. Constructor arity determines the remaining parse; names are the literal natural-number labels, not a silently changed de Bruijn convention.

Give the eleven ordinary derivation constructors tags in the order in Meaning.lean:

0 arithmetic; 1 inductionSchema; 2 k; 3 s; 4 dne; 5 instantiate; 6 exportImp; 7 reflexive; 8 leibniz; 9 mp; 10 generalize.

Print each named Term, Formula or Nat argument in its declared order. Print a finite arithmetic-membership index for tag0. For tag1, verify Bounded(a), and compute the two exact partial substitutions at zero and successor(var i), requiring successful results equal to the printed base and step. For tags5 and8, compute the exact subst? conditions in the frozen definition; failed capture checks reject. For tag6, verify i is absent from the exact free-variable list of a. Tags9 and10 print indices of the required earlier proof records, with the corresponding exact premise formulas. Other tags simply instantiate their displayed syntactic scheme. Every line's printed conclusion must equal its constructor's output. The final formula is falsum.

In particular, instantiate and leibniz retain every auxiliary variable label even if it is absent from their final conclusion. Generalize permits every natural variable label. Arithmetic tag0 uses exactly one of the nine formulas in the frozen list; its universal instances can be obtained by the actual GEN and instantiation rules. No new substitution rule or semantic axiom is built into the checker.

Bounded(a) is checked structurally exactly as the frozen definition: atoms and falsum are bounded; implication preserves boundedness; an all i body is accepted only when its body is literally imp(lt(var i,t),a), i is absent from termVars(t), and a is bounded. The exact successful substitution rule stops at a binder with the substituted label, and also stops if that label is absent from the body's free variables; otherwise it rejects capture and recurses. It does not rename a binder as an undocumented extra step.

All strings and variable labels needed by these finite checks are supplied in the proof code. A substitution may duplicate a term only as many times as there are variable occurrences in its supplied source formula. A direct implementation has a fixed polynomial bound in the combined supplied string sizes for each such substitution. With all checks expanded, a generous fixed exponential bound suffices. EFA therefore defines E by a bounded formula. Proof-list versus inductive-derivation recoding is the same elementary DAG unrolling as for C (each constructor has at most two proof children). The recursion over formula syntax is a syntactic calculation and supplies no truth predicate for unbounded formulas.

## Exact full history predicate H

Decode a bit word and read gamma(t) first. It must be followed by exactly t+1 rows, each of width 4t+11. In each row print:

1. all tape bits at coordinates -t,-t+1,...,t;
2. a one-hot head vector in that same coordinate order;
3. nine MSB-first control bits.

The initial row is entirely blank, has the head at0, and has control0. For rows0 through t-1 the control is below303 and the next row is precisely the one transition of the frozen literal table for its read bit, including the full unchanged exterior inside the displayed window. The final control is303. Any attempted move outside the displayed window rejects. The exact flat table has all606 rows, working controls0..302, and no transition from303.

This is a conventional full written history: no omitted rectangles, compressed traces, circuits, chunk claims, or unverified memory outside the displayed window. A real run of t moves from coordinate0 stays inside [-t,t], so the window loses no visited cell. The code bound in RESOURCE-BOUND.md follows by counting these actual bits.

The startup receipt uses coordinates relative to its current head. In an absolute-coordinate replay it ends at head -2, control75; compare receipt relative_ones with the actual set shifted by minus that head. This is only a frame-coordinate convention: the full history itself uses the absolute initial-head origin throughout.

## What these definitions do not prove

They make E,C,H concrete bounded predicates and justify the syntactic boundedness needed for the Parikh discussion. They do not implement the missing ordinary-to-C translation, assert an EFA consistency theorem, or validate the finite ordinary graph-definition proof library proposed for the reverse direction. Those status boundaries remain in LOGICAL-BOUNDARY.md.
