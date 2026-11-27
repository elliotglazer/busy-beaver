# Exact logical and arithmetic schemes for the reverse EFA303 printer

Date: 27 November 2026. New source-level construction. This file does not change the frozen preprocessing or template bank. It supplies the proof language and fixed arithmetic schemes consumed by the graph construction. The intended consumer is the exact top-level EFA1 of the pinned Meaning.lean.

## 1. Output language and permitted proof steps

Every output formula uses only zero, successor, addition, multiplication, binary power, equality, strict order, falsum, implication and universal quantification. E(t) abbreviates pow(2,t); it is expanded before output. No defined function or semantic predicate is added to EFA1.

The final proof consists solely of the eleven frozen constructors: one of the nine literal arithmetic axioms, a checked bounded-induction instance, K, S, DNE, successful universal instantiation, exportImp with its exact free-variable guard, reflexivity, Leibniz with two successful substitutions, MP, and generalization. Intermediate formulas may have arbitrary unbounded quantifiers. We impose no logical-rank restriction.

For bounded notation use a<=b as a<S(b). Write forall x<=t A as forall x(x<S(t)->A), and exists x<=t A as the classical negation of forall x(x<S(t)->neg A). Strictly bounded quantifiers are analogous without the successor. Every use checks that x is absent from the bound term. Conjunction, disjunction and equivalence are expanded using implication/falsum. These expansions have fixed arity and preserve the frozen Bounded grammar.

## 2. A proof scheme is a finite syntactic recipe, not a truth assertion

A scheme has a fixed finite proof skeleton, finitely many term/formula holes, declared free-variable supports, and references to previously printed closed theorem roots. Instantiating a hole substitutes its supplied syntax; it never evaluates a term or decides the truth of a formula.

The proof below may be written in natural-deduction notation with temporary hypotheses. Its translation to the actual Hilbert rows is explicit. Under assumptions Gamma, implication introduction discharges one H as follows:

- H itself is replaced by the ordinary five-row K/S proof of H->H.
- An axiom or earlier closed theorem A is lifted by K and MP to H->A.
- From transformed H->A and H->(A->B), S and two MPs yield H->B.
- If a local step generalized A to forall i A, its eigenvariable i is absent from every open hypothesis. First generalize the transformed H->A to forall i(H->A), then use the literal exportImp instance and MP to obtain H->forall i A.

Thus generalization during discharge has its actual free-variable guard paid. Repeating this for the fixed number of local assumptions leaves no ASSUME or derived-rule row in the output. Earlier closed proof roots are reused by references and K-lifting; they are not treated as new axioms.

Universal elimination is the literal instantiate constructor with the actual successful substitution. Existential introduction and elimination use the exact classical abbreviation. For elimination, from a local derivation of B under A(z), where z is absent from Gamma and B, assume neg B and derive neg A(z). Generalize z, contradict exists z A(z), discharge neg B and apply DNE. This is a fixed skeleton. It does not use a witness-extraction theorem.

The propositional abbreviations also have fixed derivations. For example, conjunction is neg(A->neg B): introduction under A,B refutes A->neg B. To extract A, assume neg A; under A obtain falsum and hence neg B, yielding A->neg B and a contradiction; use DNE. Extraction of B is analogous. Disjunction is neg A->B: elimination uses the two case implications under neg C, then DNE. Falsum elimination follows by composing K's F->(neg A->F) with DNE A. Implication composition is the K/S deduction construction. No general propositional decision procedure is required.

Equality reasoning uses the already printed reflexivity, symmetry, transitivity and function-congruence templates. Substitution of equals in an arbitrary graph formula is the actual Leibniz constructor, with a fresh argument label and checked substitution results.

A bounded induction step is emitted only after printing its exact expanded body theta(i), a structural Bounded certificate, theta(0), and forall i(theta(i)->theta(Si)). Two MPs with inductionSchema give forall i theta(i). The outer universal conclusion need not be bounded; the body theta must be.

## 3. Hygiene without renaming literal arithmetic axioms

Every graph packet has its own designated input/output labels. Its local and eigenvariable labels are chosen above all labels in the child packets and previously used fixed arithmetic templates. Child graph formulas are instantiated only at these new parent variables or terms in them. They therefore cannot be captured by an existing child binder. Repeated copies of an inner bound label in disjoint subformulas cause no interaction.

The literal arithmetic axioms keep their original labels0,1,2. Close their free labels by GEN once; instantiate their closed versions at the fresh local variables. Their fixed bound labels consequently do not capture any supplied term. This gives their ordinary parametric instances without silently renaming an axiom row.

Closed graph-equality conclusions use canonical labels chosen outside the two relevant graph formulas. A rule may first prove the same assertion with additional fresh variables. Close those variables, instantiate at the canonical variables (which are absent from every remaining inner binder), then generalize the canonical variables. This is a fixed number of UI/MP/GEN steps. No unproved alpha-equivalence rule is used.

Every operation scans actual finite labels, chooses one plus their maximum, and records the resulting literal syntax. Numerical labels are copied and compared, not enumerated up to their value. The bitlength of a new label is at most one more than the largest existing label, plus the logarithm of the number of fresh labels allocated.

## 4. Fixed arithmetic foundation from the nine axioms

All arithmetic below is proved in this output language. The identities are parameterized ordinary theorems obtained by the preceding discharge/generalization scheme. The inductions listed here are quantifier-free unless an explicit bounded witness formula is displayed.

Addition:
1. 0+x=x, by induction on x using the right-recursive addition equations.
2. S(a)+b=S(a+b), by induction on b.
3. (a+b)+c=a+(b+c), by induction on c.
4. a+b=b+a, by induction on b, using1 and2.
5. a+c=b+c -> a=b, by induction on c, using successor injectivity; left cancellation follows from commutativity.

Multiplication:
6. 0*x=0 and 1*x=x, by induction on x using addition identities.
7. S(a)*b=a*b+b, by induction on b, using6 and addition rearrangement.
8. (a+b)*c=a*c+b*c, by induction on c.
9. a*b=b*a, by induction on b using6 and7.
10. (a*b)*c=a*(b*c), by induction on c using8.
Right/left distributivity and multiplication by0/1 are then the displayed identities and symmetry. Each step is a fixed chain of the recursive axioms and equality congruences. No normalization of a parameter term's internal syntax is needed: supplied terms are holes in these identities.

Predecessors:
11. Induct on x in
    x=0 OR exists z<x (x=S(z)).
The successor witness is z=x. Its guard x<S(x) follows directly from the ninth arithmetic axiom and x+S(0)=S(x). The body is syntactically bounded. This proves the case split zero/successor for every parameter, without importing Q's predecessor axiom.

Order and differences:
12. The ninth axiom, successor injectivity and a+S(z)=S(a+z) give
    a<=b iff exists z (a+z=b).
For any such witness, z<=b: z+S(a)=S(a+z)=S(b), so the ninth axiom itself supplies z<S(b). Thus the existential may be bounded by b. This proof does not presuppose order totality.
13. Reflexivity uses witness0. Transitivity adds two difference witnesses. Antisymmetry uses addition cancellation and the fact that u+v=0 forces u=v=0; the latter follows from11 and successor nonzero.
14. Induct on b in the quantifier-free formula a<=b OR b<=a. The base0<=a has witness a. At a successor, a<=b implies a<=S(b). Otherwise write a=b+z using12. If z=0 then a=b<=S(b); if z=S(w), then a=S(b)+w and S(b)<=a.
15. Applying11 to the difference witness gives a<=b iff a=b OR a<b, and a<b iff S(a)<=b. These give discrete order.
16. Addition and multiplication preserve <= by multiplying/adding the difference witness. If a<b and d>0, write their positive differences as successors; the product of two successors is positive by7-10, so ad<bd. Positive multiplication cancellation follows by totality14 and this strict inequality.

These statements are sufficient for every bounded witness bound and interval comparison used below. Any syntactic algebraic identity in their applications is an instance of the fixed identities1-10. Products or sums containing a majorant term treat that term as an opaque parameter.

Unary power E(x)=2^x:
17. E(0)=1 and E(Sx)=E(x)+E(x) follow from the two literal power axioms and multiplication by2.
18. Induct on x to prove E(x)>=1 and E(x)>=x+1. These are quantifier-free order formulas; at the successor use doubling and x+2<=2(x+1).
19. Induct on y in E(x+y)=E(x)E(y), with x a parameter, using17 and distributivity.
20. If x<=y choose y=x+z by12. Then19 and18 give E(x)<=E(y). If x<y, z>=1 and E(z)>=2; since E(x)>=1, strict monotonicity follows.

No monotonicity of arbitrary binary pow(a,b) is used. The case0^0 is therefore not altered. All majorants used in the raw graph compiler contain only0,1,+,*,E.

## 5. Bounded division and triangular pairing schemes

For d>0 prove by bounded induction on c the formula
    exists q<=c exists r<d (c=q*d+r).
Base: q=r=0. Step: if r+1<d, retain q; otherwise discreteness gives r+1=d, and choose q+1,0. Bounds are explicit. For uniqueness, if q<q', then qd+r<(q+1)d<=q'd<=q'd+r', contradiction. Totality14 and addition cancellation give the remaining equalities. This is an implication under d>0, discharged before final generalization.

Define
    Tri(s,t): t<=s(s+1) AND 2t=s(s+1).
Induct on s in exists t<=s(s+1) Tri(s,t). At0 use0. Given t, choose t+(s+1); fixed semiring algebra verifies the new equation and bound. Positive multiplication cancellation gives uniqueness. Its recurrence is established by this very witness construction, not by adding a triangular function symbol.

Define
    Pair(a,b,c): exists t<=(a+b)(a+b+1) (Tri(a+b,t) AND c=t+b).
It has a unique value c bounded by Pi(a,b)=(a+b+1)^2+b. The square is multiplication, not a new operation. All uses of a triangular value below expand to bounded witnesses for Tri.

Tri(s,t) implies s<=t by bounded induction in the graph formula
    forall t<=s(s+1) (Tri(s,t)->s<=t).
Its successor proof uses the recurrence and uniqueness just established. Tri is monotone: s<=s' implies s(s+1)<=s'(s'+1), hence t<=t' by cancellation of2 and totality.

Bounded inverse existence is induction on c in
    exists a<=c exists b<=c Pair(a,b,c).
At0 use0,0. From a,b for c: if a=0, use b+1,0 at c+1; otherwise a=S(a0), use a0,b+1. The recurrence verifies both choices, and their bounds are <=c+1. No diagonal walk is evaluated outside this bounded induction.

For uniqueness, Pair(a,b,c) places c in the interval
    Tri(a+b,t) AND t<=c<t+(a+b)+1.
These are the intervals from consecutive triangular values. Monotonicity and discrete order make intervals with different sums disjoint. The same sum then gives the same b by cancellation, hence the same a. This proves both projections and eta using only bounded graphs.

These are fixed graph-proof schemes in old-language syntax. A temporary notation tau or pi in a derivation is expanded by its unique bounded witness; the existential-elimination scheme of section2 pays each such use. No function symbol is present in the resulting proof.

## 6. Size discipline

The arithmetic foundation and its graph definitions are fixed. Each scheme above has a finite skeleton with a fixed number of term/formula holes and temporary assumptions. Each induction body is explicitly given and its Bounded certificate is generated by the frozen grammar.

Instantiation, substitution checking, fresh-label selection, K/S discharge and the fixed number of generalizations are finite string algorithms. They copy supplied syntax a fixed number of times per skeleton step. When an induction body contains a supplied graph formula, that graph is a syntactic hole; the skeleton does not recurse on its truth or expand its represented function values.

Consequently there is a fixed numerical K for these fixed skeletons such that one instantiated packet, including primitive Hilbert conversion and its syntax checks, has size/time at most K(S+1)^K in the supplied strings and earlier proof bank. This assertion rests on the explicit finite scheme constructions above. It does not assume a general semantic completeness or witness-extraction theorem.

The following graph/SUM and nineteen-rule packets must use the same discipline and provide their own explicit finite skeletons before the whole reverse printer is accepted. This file is the logical/arithmetic foundation for that continuation, not by itself a completed reverse transport theorem.
