# Nineteen equality rules and an elementary ordinary-EFA1 printer

Date: 27 November 2026. This is the third additive proof-scheme component, following LOGIC-AND-ARITHMETIC-SCHEMES.md (ac2ea5a137d4f8d2db4ffc21149f827601cd14700ed86f649a1f1640bff6efd0) and GRAPH-SUM-SCHEMES.md (01a94bd37da251b6d5955f8d05ffb7832a3e79c920ace6e5c0690aa89fe862b1).

The input is the exact finite Equation DAG extracted by the already frozen raw_equation_printer.py and independently checked against HornRules.lean. The output is an ordinary proof of falsum in the exact top-level EFA1. This source-level printer uses unrestricted ordinary first-order reasoning; it is not a Herbrand translation, semantic-completeness argument, or proof of the forward ordinary-to-raw direction.

## 1. Equality represented by old-language graphs

For raw codes a,b, let Eq(a,b) abbreviate the universally closed ordinary formula
  forall x forall u<=B_a(x) forall v<=B_b(x)
    ((G_a(x,u) AND G_b(x,v))->u=v).
Its three outer labels are chosen canonically outside every label of G_a,G_b. Graph private binders are never captured. This is a formula spelling, not a new predicate symbol.

A common fixed helper is graph transport. From the earlier theorem Eq(a,b) and G_a(x,u), take v by T_b. Bnd_a and Bnd_b pay both guards of Eq; it gives u=v. Symmetry and literal Leibniz substitution in G_b(x,_) give G_b(x,u). The reverse transport is identical with a,b exchanged. The conclusion includes its output bound because that is part of G_b. The helper's temporary witness is fresh and eliminated by the foundation's paid existential-elimination skeleton.

A constructor View law is opened or closed using its earlier ordinary theorem root. A bounded witness is supplied only after its guard is proved. For composition and pairing those guards follow from child Bnd and Mon; for SUM they follow from the displayed trace/majorant inequalities. In the numerical alias C(0,0)=0 the special View law from the graph packet is used. No rule silently replaces the canonical G_0 with a different definition.

The proof of an Eq endpoint starts with arbitrary x,u,v, their guards and graph hypotheses, derives u=v, discharges these fixed hypotheses, and generalizes. Earlier Equation premises are closed theorem roots. They are reused by ordinary UI/MP and are never added as new axioms. This procedure also gives graph-level symmetry and transitivity when needed, using the earlier ordinary equality templates.

## 2. Exact rule inventory and fixed proof recipes

Indices below are zero-based positions in the actual nineteen-element axiom list. The historical Equation constructor name is included to prevent an index shift. C,P,U denote the numerical composition, pairing and SUM constructors; Z=0,S=1,L=5,R=9,A=13,D=17,E=21,J=25.

0 / row10: D composed P(J,Z) = J.
Open the pair graph at input x. J supplies x and Z supplies0; Pair uniquely encodes (x,0). The SUB graph decodes those same coordinates by Pair uniqueness. Diff(x,0,x) gives its unique output x. The right graph also has value x.

1 / row0: C(C(a,b),c) = C(a,C(b,c)).
Open the left composition twice: c(x)=v, b(v)=w, a(w)=u. These very witnesses close the two compositions on the right. Their bounds follow from child Mon. Conversely the same witnesses may be read in reverse order. For an arbitrary right output, its uniqueness packet identifies it with u. Any C(0,0) occurrence uses its paid View law, including nested occurrences.

2 / row1: C(a,J)=a.
The inner J value is x, so opening composition gives G_a(x,u); U_a identifies any separately given right value.

3 / row2: C(Z,a)=Z.
The outer Z graph forces its output0, as does the right Z graph.

4 / row3: C(L,P(a,b))=a.
The P graph supplies values u,v of a,b and Pair(u,v,w). L's inverse graph has the same first coordinate by Pair uniqueness. U_a identifies the arbitrary right output.

5 / row4: C(R,P(a,b))=b.
Use the identical argument with the second coordinate and U_b.

6 / row6: C(U(a,b),P(Z,J))=a.
At x, P(Z,J) is Pair(0,x,t). The unary SUM View law uniquely decodes t as (0,x), and the binary SUM zero theorem identifies its output with G_a(x,_).

7 / row7:
 C(U(a,b),P(C(S,L),R)) = C(A,P(U(a,b),b)).
For input t, Pair inverse gives n,x with Pair(n,x,t). L/R have these values; C(S,L) has S(n); thus the left argument is the unique Pair(S(n),x,t'). Unary SUM and its successor theorem give output u+z, where G_U(t,u) and G_b(t,z). On the right P forms their pair and ADD returns u+z. The SUM proof compares the separate n and n+1 traces by cross-radix eta. It does not assume that their codes or radices agree.

8 / row8: C(A,P(J,Z))=J.
Pair graph and inverse uniqueness reduce the output to x+0=x, an ordinary arithmetic axiom instance.

9 / row9: C(A,P(L,C(S,R)))=C(S,A).
Decode input t as Pair(n,x,t). The left output is n+S(x); the right output is S(n+x). Use the literal addition recursion instance.

10 / row11: C(D,P(Z,J))=Z.
The decoded difference is Diff(0,x,y), whose fixed theorem forces y=0.

11 / row12: C(D,P(C(S,L),C(S,R)))=D.
Decode t as Pair(n,x,t). The left difference is Diff(S(n),S(x),y); the fixed Diff successor theorem makes it equivalent to Diff(n,x,y). Use graph uniqueness.

12 / row13: C(E,Z)=C(S,Z).
Both outputs are1, by E(0)=1 and S(0)=1.

13 / row14: C(E,S)=C(A,P(E,E)).
The left output is E(S(x)); the right is E(x)+E(x). Use the fixed E doubling theorem.

14 / row15, premises Eq(c,a),Eq(c,b), conclusion Eq(a,b).
At x choose w by T_c. The first premise identifies w with the arbitrary a-output u; the second identifies w with b-output v. Ordinary equality symmetry/transitivity yields u=v.

15 / row16, premise Eq(a,b), conclusion Eq(C(a,c),C(b,c)).
Opening both compositions supplies two c-values. U_c identifies them. The premise at that common input identifies the outer a,b outputs.

16 / row17, premise Eq(a,b), conclusion Eq(C(c,a),C(c,b)).
Opening both compositions gives a-value u and b-value v. The premise equates u,v. Leibniz puts both outer c-graphs at the same input; U_c equates their outputs.

17 / row18, premises Eq(C(L,a),C(L,b)) and Eq(C(R,a),C(R,b)), conclusion Eq(a,b).
Given G_a(x,u),G_b(x,v), use bounded Pair inverse on u and v, obtaining (l,r) and (l',r'). Their coordinates give the two composition graph values by the View laws. The first premise yields l=l'; the second r=r'. Leibniz and Pair uniqueness give u=v. This pays extensionality using two bounded inverse witnesses, not a universal function-extensionality axiom.

18 / row19 has three exact premises and is treated in the next section.

Every row above contains a fixed number of applications of already printed graph, arithmetic and equality roots, bounded witness introductions/eliminations, and logical discharges. The source parameters a,b,c are graph-syntax holes, not ordinary numeric variables to be evaluated. Each expanded row proof is finite with a fixed copying pattern independent of their complexity.

## 3. The exact bounded induction for row19

Use B0=P(Z,J), T0=P(C(S,L),R), and D_a=P(L,P(a,R)).
The premises are precisely
  Eq(C(a,B0),C(b,B0));
  Eq(C(a,T0),C(c,D_a));
  Eq(C(c,D_b),C(b,T0)).
The direction of the third premise is retained; no implicit symmetry of the raw rule is assumed.

Fix a fresh ordinary parameter x. Define the old-language bounded formula
  phi(n) :=
    forall t<=Pi(n,x)
    forall u<=B_a(t)
    forall v<=B_b(t)
      ((Pair(n,x,t) AND G_a(t,u) AND G_b(t,v))->u=v).

There is no unbounded quantified function or value witness in phi. Pair,G_a,G_b are the literal bounded formulas already printed. The bound of t is independent of t; the bounds of u,v are independent of their own variables. All private binders are fresh. Thus the structural Bounded certificate for phi is generated directly by the frozen grammar.

Base. Suppose Pair(0,x,t), G_a(t,u),G_b(t,v) with the indicated guards. Z and J at input x, together with this Pair fact, construct G_B0(x,t). The composition View laws then construct G_C(a,B0)(x,u) and G_C(b,B0)(x,v), paying their bounds by Mon_a,Mon_b. The first premise yields u=v. Discharge and generalize t,u,v, giving phi(0).

Step. Assume phi(n), and fix t',u',v' witnessing the antecedent of phi(Sn). Pair inverse totality at coordinates (n,x) supplies a unique t<=Pi(n,x) with Pair(n,x,t). T_a and T_b at t give u<=B_a(t),v<=B_b(t). The induction hypothesis gives u=v.

The L/R View laws at t identify its coordinates as n,x. Consequently G_T0(t,t') follows from Pair(Sn,x,t') and uniqueness. Take the unique pair k representing (n,Pair(u,x)); the nested Pair graph constructs G_Da(t,k). Replacing u by v via equality constructs G_Db(t,k) as well. These are existential graph constructions with their ordinary Pi bounds; no new function symbol is used.

T_c at k gives w. The second premise, applied at input t, compares the constructed G_C(a,T0)(t,u') with G_C(c,Da)(t,w); hence u'=w. The third premise compares G_C(c,Db)(t,w) with G_C(b,T0)(t,v'); hence w=v'. Transitivity gives u'=v'. Every composition bound is derived from its View introduction law.

Discharge the fixed local hypotheses and generalize t',u',v', obtaining phi(n)->phi(Sn). GEN n is legal: n is absent from all remaining open hypotheses. The three premise roots are closed theorems; x remains a parameter. Emit inductionSchema for phi, then its two MPs and UI. Finally GEN x.

To obtain Eq(a,b), take arbitrary input t and its bounded inverse pair n,x<=t. The proved phi(n), instantiated at that x, applies to t because Pair's bound gives t<=Pi(n,x). It equates arbitrary graph outputs u,v. Eliminate n,x, discharge output hypotheses and close the endpoint in its canonical labels. The resulting proof uses exactly one new bounded-induction instance phi for this raw row.

This is the syntactic version of the recursive uniqueness argument. It does not pass through model existence or a completeness theorem.

## 4. Closing target (0,4)

The extracted target is Equation(0,4), where 4=C(1,0)=C(S,Z).
Print G_0(0,0) directly. Z and S followed by the composition View law give G_4(0,S(0)). Their bounds are paid by the packet lemmas. Instantiate Eq(0,4) to obtain 0=S(0); the ordinary equality symmetry template gives S(0)=0. Close/instantiate literal arithmetic axiom0 at x=0 and apply MP to obtain falsum.

The numerical target1 of the full raw calculus is not itself interpreted as an ordinary formula. The frozen Horn/residual extractor first turns its bridge firing into Equation(0,4), correctly handling zero, dummy2, partial Horn spines and bridge7324. That preprocessing remains part of the complete reverse route.

## 5. Explicit global scheduler

Input is the frozen single-integer raw proof code p. Run the accepted bounded raw verifier and residual extractor. On invalid input return a fixed failure flag; the claimed implication concerns accepted target1 inputs. On a valid input retain the shared Equation DAG and its exact root (0,4), together with the actual raw/Equation parse records.

Let N be the maximum of all raw term codes occurring in the extracted DAG, all source parameters in its nodes, and the fixed finite code stock used by the base graph library. One may instead use any fixed polynomial bound in p for this maximum. Every listed integer field is bounded by its enclosing explicit proof code, apart from that fixed stock. The extraction recipe already provides a polynomial-bit Equation code; no term evaluation is used to obtain N.

Initialize the fixed ordinary arithmetic/equality bank. For c=0,1,...,N, parse its residue and Cantor children. Code0 uses Z. Residue1 uses the distinguished atom packet or unused-atom Z. Residues0,2,3 use composition,SUM,pairing; for c>0 both children are <c. Store the graph, majorant, View and T/U/Bnd/Mon root indices. Inverse Cantor on syntax codes is an arithmetic string operation; a simple bounded numerical search through coordinates <=c is also sufficient for the elementary bound. The only constructor readback alias C(0,0)=0 has its extra View root stored at0.

Next scan the Equation DAG in its already checked topological row order. Select the exact one of the nineteen rule recipes; retrieve graph packets and earlier Equation theorem roots; append the resulting primitive ordinary rows and save its Eq endpoint index. No recursive copying of earlier proof derivations is necessary, but even fixed-polynomial copying is allowed by the bound below. At the selected root append section4 and serialize the actual ordinary proof list with the frozen token/gamma convention.

The hypothesis that all needed constructor subcodes have packets is checked from the actual numerical equalities in each Equation rule. Each child of a positive constructor is smaller. All compound codes used to expand a rule are subcodes of that node's endpoint or of its explicit referenced premise endpoints, or lie in the fixed stock. There is no lookup of an unregistered arbitrary function.

All freshness choices scan the literal syntax and take fresh labels above its maximum; labels are data, not loop bounds. Every proof row includes its actual formula and exact constructor parameters. Each substitution and exportImp guard is checked as the row is emitted.

## 6. A fixed-height elementary bound

Let S measure the total serialized syntax, ordinary proof bank, root arrays and working strings already present. Each fixed graph/rule packet uses a finite syntactic algorithm with a fixed number of holes and local assumptions. Substitution, hygiene scans, graph expansion, bounded-certificate construction and the stated Hilbert conversion use at most a fixed polynomial in S plus the input size. This follows from the recipes, not from an unspecified decision procedure or semantic completeness.

Choose fixed integers K>=2 and C>=2 dominating all finite skeleton sizes and their string-operation exponents. These constants are effectively obtainable by inspecting the finite printers; they need not be small. If q=p+C+K+2, a conservative stage recurrence is
  S_0<=q^K,   S_(j+1)<=(S_j+q)^(K+2).
The graph stage count is at most N+1 and the Equation stage count at most the number of input rows. Both are bounded by a fixed polynomial in p (the decoded explicit code convention gives an even smaller bound). The bounded numerical syntax-unpair searches are likewise absorbed in a fixed polynomial factor.

For suitable fixed d,
  total syntax and string-operation time <= 2^(2^(q^d)).
For example, taking logarithms of the recurrence bounds log S by
(K+3)^j times a polynomial in q; since j<=q^c for fixed c, this is <=2^(q^d) after enlarging fixed d. The accumulated running time is the number of stages times their fixed-polynomial operation costs, still of the same displayed form after changing d.

The ordinary output is an explicit gamma-coded proof integer. Its bitlength is a fixed polynomial in the serialized row fields and their bitlengths, so its numerical value is bounded by
  2^(2^(2^(q^d)))
after another fixed adjustment. An additional exponential level bounds a fully explicit computation history for the string algorithms, their scratch arrays, and all verification records if desired. These are fixed-height bounds in the original EFA language using unary E(t)=pow(2,t). They are therefore available in EFA; no variable-height tower totality is assumed.

The bound deliberately depends on the numerical input p, not only |p|. It is an elementary internal printer bound, not an efficient algorithm claim.

## 7. Internal verification in EFA and scope

Expand all fixed programs and proof-checkers as bounded arithmetic computation predicates under the preceding explicit cap. Their loops manipulate coded finite strings, proof rows and numeric syntax fields. Stack depth is bounded by the supplied syntax length; copying and substitution use bounded positions. Cantor parsing can use bounded arithmetic search. The exact proof-checker tests only syntax, earlier indices, the fixed axiom list, literal substitution, Bounded certificates and side conditions.

Prove the scheduler invariant by bounded induction on its stage counter: the stored packet syntax has the displayed definition; each stored root is the endpoint of an accepted ordinary proof prefix; every reference is earlier; and the cumulative size is within the stage bound. For a constructor stage, the only semantic-looking statements T/U/Mon are *formulas with accepted derivation roots*. The invariant does not assert their truth and hence uses no reflection principle. Fixed packet correctness is verified by the literal local Hilbert rules and the bounded-induction axiom syntactic check. The row19 stage uses exactly phi from section3.

The same bounded-prefix reasoning handles each finite string subroutine under its explicit cap. The total-time majorant supplies the finite computation code. This yields, with the frozen raw and ordinary proof predicates,
  EFA1 proves RawRef_C(p) -> exists r OrdinaryRef_EFA1(r).
It also yields the displayed elementary bound on r and an elementary printer at the source-proof level.

This note supplies a complete informal syntactic scheme for that direction, subject to independent review of these three source files and the already frozen preprocessing. It does not claim a materialized complete Hilbert bank, a Lean proof, or completion of ordinary EFA1 -> raw C. In particular nothing here replaces arbitrary ordinary consistency by Herbrand consistency, and nothing here assumes a uniform evaluator for the represented raw functions.
