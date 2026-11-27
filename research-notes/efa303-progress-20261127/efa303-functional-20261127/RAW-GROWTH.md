# A lower bound for general finite-type function lowering into exact raw C

Status: author-proved mathematical argument, supplied for independent review. It concerns preservation of unary function meanings for every finite-type term. It does not claim any lower bound or separation for refutation transport OC.

## 1. The exact canonical raw-function interpretation

Use comp(a,b)=4 pair(a,b), pairCode(a,b)=4 pair(a,b)+3, sumCode(a,b)=4 pair(a,b)+2 with Cantor pair(a,b)=(a+b)(a+b+1)/2+b. These are the literal constructors in Meaning.lean, lines3360--3362, SHA7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe.

Interpret raw0 as zero before decoding. Codes congruent to1 modulo4 are atoms:1 successor,5/9 the Cantor projections,13 decoded addition,17 decoded proper subtraction,21 unary2^x,25 identity; every unused atom is zero. All other positive codes decode uniquely to their two children. Composition and pointwise pairing have their usual meanings. At input pair(n,z), SUM(a,b) has value

    F_a(z) + sum_{i<n} F_b(pair(i,z)).

This is the same standard interpretation used in the frozen reverse comparison. C(0,0)=0 is the sole constructor self-alias and is handled by the first zero clause. This section defines functions externally on standard naturals; it asserts no uniform elementary evaluator for arbitrary raw codes.

## 2. Description size is controlled by literal code length

Let b(c)=max(1,bitlength(c)). Let L(c) be the number of leaves of its fully expanded constructor tree and N(c) the total number of nodes. Atoms have L=N=1. Each non-atomic node has two strictly smaller children and hence N(c)=2L(c)-1.

For every positive constructor c=4pair(a,b)+tag with tag in{0,2,3},

    b(a)+b(b) <= b(c).

If both a,b are positive, 4pair(a,b)>=8ab and the inequality follows from the two binary logarithm bounds. If just one child is0, 4pair(a,b)>=4max(a,b), giving the inequality with b(0)=1. If both are0, the only positive constructors are2 and3, both of bitlength2. The exceptional comp(0,0)=0 has already been treated as an atom.

Induction therefore yields L(c)<=b(c), and

    N(c)<=2b(c)-1.

No sharing convention is hidden: this is the expanded tree associated with the actual single integer code. Repeating a child in a Cantor pair also pays for its binary digits.

## 3. A uniform growth-rank envelope

Define E_0(X)=X and E_(r+1)(X)=2^(E_r(X)). Put X=max(4,x). Each F_c has a height h(c) satisfying

    F_c(x) <= E_(h(c))(X),             h(c)<=4N(c)<8b(c).

Take h=1 for every atom. The protected atomic functions all satisfy the displayed envelope; both inverse pair coordinates are<=x, decoded addition is<=2x, subtraction is<=x, successor is<=x+1, EXP is2^x, and all other cases are smaller.

For composition use h(C(a,b))=h(a)+h(b). Since E_(h(b))(X)>=4, both max(4,F_b(x)) and F_b(x) are at most that bound. Monotonicity and E_r(E_s(X))=E_(r+s)(X) give the result.

For pointwise pairing take h(P(a,b))=max(h(a),h(b))+2. Set U=E_max(h(a),h(b))(X)>=4. Cantor pairing is at most(2U+1)^2, and

    (2U+1)^2 <= 2^(2U) <= 2^(2^U)=E_2(U).

The first inequality holds at U=4 and persists with increasing U: the left side's successive ratio is less than4, the right side's ratio is exactly4. The second uses2U<=2^U.

For SUM put r=max(h(a),h(b)+2). Decoding x as pair(n,z) gives n,z<=x. Every i<n also satisfies i<=x, so pair(i,z)<=E_2(X). Hence each summand is<=E_(h(b)+2)(X), and the initial value is<=E_(h(a))(X). With U=E_r(X)>=X,

    F_SUM(a,b)(x) <= (X+1)U <= 2U^2 <= 2^(2U) <= E_2(U).

Thus h(SUM(a,b))=max(h(a),h(b)+2)+2 works. The inequality2U^2<=2^(2U) holds at4 and thereafter by the same ratio argument. The three height recurrences give h(c)<=4N(c) by ordinary induction on the constructor tree. No value of F_c is evaluated in that proof.

## 4. Consequence for a GENERAL semantic finite-type lowering

In NORMALIZATION-BOUNDARY.md use the same fully typed term t_n, but replace the successor symbol s by the first-order constant EXP:x->2^x. There are still exactly12*2^n+6n+3 fully annotated syntax nodes. The general endomorphism-squaring calculation now gives the unary function

    t_n(x)=E_(H_n)(x),     H_0=2, H_(n+1)=2^(H_n).

Suppose any raw code c denotes this function at every input. Evaluating the two established growth descriptions at x=4 gives

    E_(H_n)(4) = F_c(4) <= E_(h(c))(4).

Strict monotonicity of E_r(4) in r forces H_n<=h(c)<8b(c). Therefore

    b(c)>H_n/8.

This applies to ANY extensionally equivalent raw code under the canonical standard interpretation, not just a code obtained by expanding the lambda normal form. Since H_n eventually exceeds every fixed-height elementary function of the fully printed input size, there can be no elementary procedure which maps EVERY such typed term to an extensionally equivalent raw code, with an elementary bound in its input code. The result already holds with no higher-type recursor; only lambda abstraction/application and one first-order EXP symbol are used.

Explicit variable names and fully expanded types contribute at most an extra polynomial/logarithmic factor to the displayed node count. Coding the entire typed term by a binary natural adds one exponential. These fixed elementary overheads do not absorb the unbounded tower H_n.

## 5. The scope distinction matters

This rules out a general semantic lowering as the final elementary black box in the proposed functional-interpretation route. It does NOT rule out an elementary transformation specifically of derivations of contradiction. Such a transformation need not preserve the meanings of all intermediate witness functions, and might exploit cancellations, arithmetic proof structure, or an invariant of the particular terms produced from ordinary EFA1 proofs. No claim is made that the entire stress family occurs in the necessary portions of actual refutation realizers.

The exact desired OC implication is still open. A proof of it must avoid demanding this impossible general semantic function compiler, or prove a restriction on the generated intermediate functions sufficient for a different construction. The result says nothing adverse about the separately accepted C-to-full-history resource bound or the ordinary reverse proof printer.

## 6. Executable checks

raw_growth.py checks every raw code below100001 for child decrease, exact constructor decoding, full-tree leaf/node identities and the proposed rank bounds. It also checks789506 positive constructor bitlength inequalities and the elementary envelope inequalities for4<=U<=1000. These checks are finite tests; the all-code proof is Sections2--3. The recursor-free typed term family was separately typechecked in normal_form_family.py. No numerical evaluation of the large EXP-iteration functions is attempted.
