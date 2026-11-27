# Ordinary PRA refutations and the symbolic iteration calculus

This proof concerns full first-order PRA, including unrestricted quantified intermediate formulas. It uses the public ordinary language specified in the frozen PRA10832 manuscript, independently of that machine's table. Four fixed finite arithmetic certificates below are the only equality arithmetic seeds needed for the ground-instance Boolean compiler. The argument builds proof objects primitive recursively; no call to a universal evaluator for variable primitive-recursive descriptions occurs.

## Syntax and elementary proof constructors

The auxiliary equational language has every PR description as in ordinary PRA and free terms in a nonempty context. Its derivation lines are reflexivity, symmetry, transitivity, finite-arity congruence, simultaneous term substitution, the zero/projection/composition defining equations, both primitive-recursion equations, and the Goodstein uniqueness rule. The latter, with n distinguished and parameters a, concludes F(n,a)=G(n,a) from the three ACTUAL preceding equations

    F(0,a)=G(0,a);
    F(Sn,a)=W(n,F(n,a),a);
    W(n,G(n,a),a)=G(Sn,a).

Its step W is an arbitrary term with the indicated variable slots. The three premises are proof objects, not a new local hypothesis rule. If the implementation requires a genuine parameter, add one unused variable in the construction and later substitute zero for it. A closed equation is handled in the one-variable unused context. The source checker equation_checker.py prints precisely the nine tags and checks all function arities, terms, substitutions, old references and the three Goodstein premises.

For an n-ary target function built by composition with a NULLARY outer g, normalize g to the old language first. A nullary normalized g is Zero(0), or Comp(0,h,[g_i]) with h of positive arity and each g_i nullary. Recursion has positive arity, so these cases are exhaustive. Lift_k(Zero(0))=Zero(k) and Lift_k(Comp(0,h,[g_i]))=Comp(k,h,[Lift_k(g_i)]). Replace the nullary-outer composition by this Lift_k. Structural induction on g constructs an ordinary/equational proof that Lift_k(g)(xs)=g(), using the defining equations and component congruence. No closed value of g() is evaluated. All other constructor, term and formula translations are homomorphic. Thus a refutation in the broader language maps to a refutation in the normalized one and conversely by inclusion, primitive recursively with a verifier-preserving proof. Induction remains quantifier free under this substitution. This accounts also for k=0 and arbitrarily nested nullary compositions.

A finite case split is DERIVED in the auxiliary calculus. If F(0,a)=G(0,a) and F(Sn,a)=G(Sn,a) have been proved, take W(n,u,a)=F(Sn,a) independent of u. The Goodstein premises are respectively the base, reflexivity, and the given step. This proves F(n,a)=G(n,a). Finite permutations of the variable context and simultaneous substitution place the split at any required variable. For a term context F in an arbitrary supplied function symbol or a large PR description, its mere well-formed syntax is sufficient for reflexivity and term congruence.

Write N(0)=1, N(Sn)=0, and Sel(0,x,y)=x, Sel(Sn,x,y)=y. Let AND(x,y)=Sel(x,0,y), OR(x,y)=Sel(x,y,1), and IMP(x,y)=Sel(x,1,y). Truth and falsity are 1 and 0. Use addition ADD, truncated subtraction SUB(n,y)=y minus n, and MUL recursing on its first argument. Define

    E(x,y)=N(ADD(SUB(x,y),SUB(y,x))),     M_b(x)=MUL(b,x).

The exact description trees are assembled independently in check_seeds.py. The following four finite free-variable EQUATION proofs have been computed, then checked at the stated conclusion from their individual old references:

    E(x,x)=1                                            73 lines
    SUB(Sx,Sy)=SUB(x,y)                                 43 lines
    E(x,0)=N(x)                                          34 lines
    M_{E(x,y)}(x)=M_{E(x,y)}(y)                         672 lines.

The whole 1,990-node shared string DAG is equation-seeds.json (33,192 bytes), SHA-256 9c7f06eb86e730725ea37c35160929078c1a1e18b6a5a01dc6159f850c84a198. Each row uses only one of the nine stated equation rules. The independent checker reconstructs all elementary function descriptions directly and rejects a changed mask conclusion. Reflection is unnecessary: each fixed certificate can be expanded literally into a proof template, and all uses below are ordinary substitutions in these 822 rows. These finite computations replace the unbounded specialized historical Booleanization constructors as theorem inputs.

## Boolean compiler

For any quantifier-free formula A, recursively replace every equality by E(t,u), falsity by 0, and implication by IMP; use N, AND, OR for corresponding logical abbreviations when convenient. The Booleanizer ALWAYS uses E, including on literal zero, so substitution commutes exactly by a syntactic identity. The zero seed is needed only for arithmetic successor separation. For any term p produced by this Booleanizer the equation p=N(N(p)) has a uniform proof. More generally, any true finite Boolean identity in the terms of the indicated truth tables, with normalized inputs N(z_i), has an equation proof: successively split each variable z_i into zero or successor. At a leaf each normalized input reduces to a fixed 0 or 1 and only the connective defining equations are needed. When inputs are arbitrary already-normalized p_i, substitute z_i=N(p_i) and use p_i=N(N(p_i)). For the normalization theorem itself use this case construction on a single N-term or the specified connective with already-normalized subterms. This handles any number of propositional atoms by finite recursion. For an atom E(t,u) its defining equation gives the N-term immediately. There is no experimental four-atom cap in this construction.

If a split needs a term-valued identity rather than a Boolean one, the same derived case rule applies with extra unused parameter terms. For Boolean b, M_b(v) has value 0 in the b=0 branch and v in the b=1 branch by the MUL recursion and the zero equation for ADD. Therefore for ANY supplied finite-arity function symbol F one can construct

    M_b(F(x1,...,xk))=M_b(F(M_b(x1),...,M_b(xk))).

First prove the equation with b=N(z) by the two cases z=0 and z=Su. Each case reduces masks, leaves F itself untouched, and uses reflexivity. Then substitute z=N(b) and use normalization. This operation does not inspect or run the code of F. Similarly M_{AND(b,c)}(v)=M_b(M_c(v)) for Boolean b,c, by four cases. The case for k=0 is literal.

To Booleanize an equality inference, put g equal to the conjunction of its Boolean equality antecedents (empty conjunction 1). For each antecedent e=E(x,y) the truth-table identity AND(g,e)=g and the mask-composition identity let us apply M_g to the fixed equality-mask seed and conclude M_g(x)=M_g(y). Symmetry or transitivity of these masked equations supplies the masked endpoints of the corresponding equality axiom. In function congruence apply the displayed arbitrary-F identity, replace every M_g(x_i) by M_g(y_i) by ordinary equational congruence, then use its other direction at the y's. The result is M_g(s)=M_g(t). From this derive M_g(E(s,t))=g by the same mask identity with F=E, replacement of one masked argument by the other, the diagonal seed, and M_g(1)=g. Finally the Boolean identity IMP(g,e)=IMP(g,M_g(e)) and IMP(g,g)=1 give IMP(g,E(s,t))=1. Truth-table currying yields the chain of implications for the original finite antecedent list. These operations handle predicate equality as reflexivity, symmetry, transitivity and all finite function congruence schemas. They preserve actual earlier proof references.

For a defining axiom instance one has the literal source equation s=t directly from DEF, REC0 or RECS. Inside E(s,t) replace t by s by equational congruence and use the diagonal seed. For separation E(Sx,0)=N(Sx)=0 by the zero seed. For injectivity substitute (x,y) and (y,x) in the successor-subtraction seed and apply ADD, N and the E definition to obtain E(Sx,Sy)=E(x,y), then IMP(e,e)=1. Ordinary definitional axioms at all arities and successor axioms thus have uniform closed source proofs of their Booleanized matrices. These proofs may be specialized to ANY tuple of terms by the simultaneous substitution rule.

## Induction with all quantifier-free formulas and arbitrary parameters

Represent an ordinary quantifier-free A(n,a) by p(n,a)=b(A). Abstract its expression into an actual PR function description using projections and composition. The defining equation that its application is the expression is obtained by structural induction on that expression. Define

    d(n,a)=AND(p(n,a),N(p(Sn,a))),
    w(0,a)=0,
    w(Sn,a)=Sel(d(n,a),w(n,a),n).

These are legal fixed descriptions constructed from A, with the recursion coordinate first. Set D(n,a)=d(w(n,a),a). For any given term context H(x,a), the identity H(Sel(c,x,y),a)=Sel(c,H(x,a),H(y,a)) has a proof by the two cases c=0 and c=Su, just the Sel equations and reflexivity. Applying this to d and the recurrence for w gives

    D(Sn,a)=OR(D(n,a),d(n,a)).

Indeed if d=0 the new D is its previous value; if d=1 the new D is d(n,a)=1. The conversion is a Boolean truth-table identity using normalization of d and D. This step does not assume d can be evaluated on arbitrary argument terms. For

    R(n,a)=AND(p(0,a),AND(N(p(n,a)),N(D(n,a))))

the Boolean tautologies give R(0,a)=0, and after the displayed D recurrence,

    R(Sn,a)=AND(R(n,a),N(p(Sn,a))).

At the step, both sides simplify as p(0) and not p(n) and not p(Sn) and not D(n); this is a finite truth table in the four normalized subterms. Apply Goodstein to the two functions R and 0 with W(n,u,a)=AND(u,N(p(Sn,a))). The base and step just obtained plus W(n,0,a)=0 are its actual preceding premises. Hence R(n,a)=0. This is exactly what is needed for the universal witness matrix

    U_A: (A(0,a) and not A(n,a)) implies
         (A(w(n,a),a) and not A(Sw(n,a),a)).

Truth-table rearrangement converts R=0 into b(U_A)=1; D(n,a) unfolds to the Booleanized right conjunction by literal substitution commutation. All displayed ‘and’, ‘not’ and ‘implies’ can be expanded into the selected Hilbert basis. Under Boolean evaluation their usual definitions agree with AND, N and IMP by the same finite cases. For no genuine parameter use a dummy variable in this construction and substitute zero at the end. No restriction on the formula or its parameters has been introduced.

In ordinary first-order logic each instance of the actual induction schema follows from U_A without using arithmetic. From A(0,a) and forall n(A(n,a) implies A(Sn,a)), if not A(n,a), specializing this universal step at w(n,a) contradicts the two conjuncts delivered by U_A. Generalize the fresh n and discharge the hypotheses by ordinary propositional and universal rules. Under the de Bruijn conventions choose fresh indices for that n and shift parameters in the two premise universals. Unfolding the displayed capture-free substitutions gives exactly the original induction instance. This proof never assigns a Boolean meaning to a quantified intermediate formula.

## Eliminate first-order logic and compile the ending

Take an annotated ordinary refutation. In its finite used signature, replace each induction axiom by the above pure first-order proof from a universal U_A premise. Move the defining and successor axioms to their universal closures. Replace arbitrary logical equality replacement by a proof from universal equality reflexivity, symmetry, transitivity and the finitely many function congruence axioms for symbols in the refutation. The proof of equality replacement proceeds on the given term/formula, with symmetry supplying reverse implications in antecedents and a fresh eigenvariable in the universal case. The output is a pure first-order refutation from finitely many universal premises with quantifier-free matrices. Each premise class has just been supplied a uniform equation proof of its Booleanized matrix equal to one.

Apply the PRA-internal cut-reduction and ground-extraction construction in HERBRAND-PRA.md. It yields finitely many actual closed tuple instances of these SAME matrices with a joint contradictory truth table on their finitely many syntactic ground equality atoms. Keep a label and tuple for each existential-prefix origin; on stripping the last existential, record the completed tuple. Repeated premise occurrences can use separate labels; if identical formulas merge in a set sequent they can retain all their labels, copying a used occurrence into its universal closures if necessary. The final truth-table proof uses their ground formulas regardless of duplicate labels. There is no quantifier-free induction on an unbounded satisfaction predicate.

Consequently A1 -> ... -> Am -> false is a propositional tautology on its ground atoms. The Boolean finite-case construction proves b(A1 -> ... -> Am -> false)=1 as an actual equation. For each j, specialize its already proved universal-matrix equation to the extracted ground tuple to get b(Aj)=1. From IMP(x,y)=1 and x=1, substitute the second equation into the first and reduce IMP(1,y)=y to obtain y=1. Iterating this yields the EQUATION 0=1. The case of zero instances is excluded by the same truth table (a false empty disjunction is not valid). No closed PR term value, semantic truth for the natural numbers, or consistency assumption is used.

All transformations are bounded primitive-recursive syntax transformations. The four seed rows are fixed, term and formula abstraction walks the given finite syntax, case splitting builds at most two proof subtrees per split variable, and every property for a large F is a substitution of that supplied syntax into a finite two-case construction. Goodstein consumes only three previously generated proof objects; witness descriptions and argument substitutions are built structurally. Pure first-order rank reduction has its own explicit structural primitive recursions. Inspect the full finite proof list with the Boolean product of its local verifier tests, old-pointer inequalities and typed endpoint equalities. Each construction establishes that product for its new lines by the specified local rules. A bounded postorder induction on subexpressions, and a finite-list induction on the ordinary proof, are quantifier-free induction on these PR products. This proves in PRA that an ordinary refutation yields a checked equational proof of 0=1. The remaining map from the equation calculus into the numerical eleven-schema Horn proof is addressed separately.
