# Bounded graph and SUM proof schemes for the exact EFA303 reverse printer

Date: 27 November 2026. Additive continuation of LOGIC-AND-ARITHMETIC-SCHEMES.md (SHA256 ac2ea5a137d4f8d2db4ffc21149f827601cd14700ed86f649a1f1640bff6efd0). These are old-language syntactic proof recipes, not assertions of soundness in an intended model. They consume only previously printed closed ordinary EFA1 theorem roots. The final consumer is top-level EFA1 in the frozen Meaning.lean. They do not evaluate the functions denoted by arbitrary raw codes.

## 1. Packet invariant and literal syntax

For each natural raw code a the compiler constructs a finite bounded formula G_a(x,y), a term B_a(x) using only 0,1,+,*,E with E(u)=pow(2,u), and ordinary EFA1 derivations of:

T_a: forall x exists y<=B_a(x) G_a(x,y);
U_a: forall x forall y<=B_a(x) forall z<=B_a(x)
       (G_a(x,y) AND G_a(x,z) -> y=z);
Bnd_a: forall x forall y (G_a(x,y)->y<=B_a(x));
Mon_a: forall x forall z (x<=z -> B_a(x)<=B_a(z)).

Every G includes its displayed output bound as an outer conjunct. Every abbreviation is expanded before a proof row is printed. All quantifiers inside G are guarded by old-language terms, independent of their own quantified variable. Designated input/output variables and private binders follow the fresh-label policy of the foundation. Child packets have no free variables except their designated input/output arguments.

T/U/Bnd/Mon are theorem names for earlier row references, not new axioms. Applying T at a new input consists of UI and MP. U may be used at arbitrary outputs after Bnd supplies its explicit guards. Equality replacement in any bounded graph is a literal Leibniz row.

At each constructor the compiler also prints its introduction/elimination law (a View law), universally closed in the displayed arguments. These laws let rule packets open and close a constructor graph with a fixed number of logical steps. The laws use only the child graph syntax, not represented function symbols. Quantifiers in the *theorem* may be unbounded; the graph bodies and induction matrices may not.

## 2. Base packets

Write Pi(a,b)=(a+b+1)(a+b+1)+b and Pair(a,b,c) for the bounded formula already constructed in the foundation. The following graph definitions include y<=B(x); redundant output bounds are harmless.

- Z, code0: B=0; G is y<=0 AND y=0.
- S, code1: B=x+1; G is y<=x+1 AND y=S(x).
- J, code25: B=x; G is y<=x AND y=x.
- E, code21: B=E(x); G is y<=E(x) AND y=E(x).
- L, code5: B=x; G is y<=x AND exists v<=x Pair(y,v,x).
- R, code9: B=x; G is y<=x AND exists u<=x Pair(u,y,x).
- ADD, code13: B=2x; G is y<=2x AND
  exists u<=x exists v<=x (Pair(u,v,x) AND y=u+v).
- SUB, code17: B=x; G is y<=x AND
  exists u<=x exists v<=x (Pair(u,v,x) AND Diff(u,v,y)),
  where Diff(u,v,y) is y<=u AND
       ((u<=v AND y=0) OR (v<u AND v+y=u)).
- Every other positive atom (code congruent to1 modulo4) uses the Z packet with its own labels.

Existence for L/R/ADD uses the bounded inverse Pair theorem. Uniqueness uses Pair injectivity followed by arithmetic equality. The output bounds follow from both inverse coordinates being <=x. For SUB split u<=v or v<u by totality. In the second case the bounded difference theorem supplies y<=u with v+y=u; cancellation gives uniqueness. The cases are disjoint, and each has the claimed output bound.

The fixed Diff library also proves Diff(u,0,u), Diff(0,v,0), and
Diff(Su,Sv,y) iff Diff(u,v,y). For the last formula successor order compatibility identifies the two order cases; in the positive-difference case S(v)+y=S(u) iff v+y=u follows from addition identities and successor injectivity. This proof uses no induction beyond the already printed arithmetic foundation.

Each atomic bound is monotone by the fixed addition/E/order lemmas. Atom packets do not assume arbitrary binary-power monotonicity.

## 3. Composition and pairing

For composition c=C(a,b)>0 set
  B_c(x)=B_a(B_b(x)),
  G_c(x,y) := y<=B_c(x) AND
     exists v<=B_b(x) (G_b(x,v) AND G_a(v,y)).
Totality: choose v by T_b and y by T_a at v. Mon_a and v<=B_b(x) give the outer bound. Uniqueness: two graph witnesses v,v' agree by U_b; use Leibniz to put both G_a facts at the same input, then U_a. Monotonicity is Mon_b followed by Mon_a.

The only numerical composition alias is C(0,0)=0. Its canonical packet is the Z packet, not a second definition. Print the additional View law
  G_0(x,y) iff exists v<=B_0(x) (G_0(x,v) AND G_0(v,y)).
Forward choose v=0; reverse both graphs force v=y=0 and the Z output bound. This pays every use of C(a,b)'s View law even when a=b=0.

For c=P(a,b)=4 pair(a,b)+3 set
  B_c(x)=Pi(B_a(x),B_b(x)),
  G_c(x,y) := y<=B_c(x) AND
    exists u<=B_a(x) exists v<=B_b(x)
      (G_a(x,u) AND G_b(x,v) AND Pair(u,v,y)).
Use T_a,T_b then total Pair for T_c. Pair's bound plus monotonicity supplies the outer bound. Two witnesses agree by U_a,U_b, then Pair uniqueness gives U_c. Mon_c is the fixed polynomial monotonicity of Pi after Mon_a,Mon_b.

The View laws omit the outer output bound on the right: it is derivable from the child bounds and the monotonicity just displayed. The right-to-left construction uses those derivations explicitly. Pair has no zero-code alias. The residue2 constructor SUM also has no zero-code alias, even at code2.

## 4. Fixed digit library in old language

For m>=1 put B=E(m), S_i=E(mi), and define
  Dig(m,C,i,d) :=
    d<B AND exists q<=C exists r<S_i
      (C=q S_(i+1)+d S_i+r).

This is a bounded formula. E's addition law gives S_0=1 and S_(i+1)=B S_i. B>=1 and S_i>=1.

Digit totality and uniqueness are a fixed two-division proof. Divide C by S_(i+1), obtaining quotient q and remainder R<S_(i+1). Divide R by S_i, obtaining digit d and remainder r<S_i. If d>=B, R=d S_i+r>=B S_i=S_(i+1), contradiction. These give Dig. Its q<=C guard follows from the division theorem. For uniqueness, d S_i+r<S_(i+1) by d<B and r<S_i; first division uniqueness identifies q and this combined remainder, and second division uniqueness identifies d,r. There is no encoded-sequence existence assumption.

The append law has hypotheses C<S_(j+1), v<B, and conclusion for C'=C+v S_(j+1):
  C'<S_(j+2);
  Dig(m,C',j+1,v);
  forall i<=j forall d<B (Dig(m,C,i,d)->Dig(m,C',i,d)).

For the new digit use quotient0,remainder C. For an old i<=j, bounded differences supply k<=j+1 with i+1+k=j+1. By E's addition law,
  S_(j+1)=S_(i+1) E(mk).
Replace the old quotient q by q+v E(mk), leaving d,r unchanged. The new decomposition proves q'<=C', since S_(i+1)>=1 and all summands are nonnegative. The code inequality is
  C'<(v+1)S_(j+1)<=B S_(j+1)=S_(j+2).
These operations are fixed algebraic identities with parameter terms as holes. In particular no multiplication expression is expanded into a number of additions depending on its value.

To retain a bounded formula after replacing q by q', existential introduction first supplies the proved bound q'<=C'. The generalization of i,d occurs only after their temporary guarded hypotheses have been discharged. All digit statements are derived from ordinary arithmetic roots using the foundation's fixed classical logical compiler.

## 5. Exact SUM definition and its fixed-bound existence induction

Take child packets a,b. For arbitrary n,x define the old-language terms
  Q=Pi(n,x), A=B_a(x), D=B_b(Q), T=A+nD,
  m=T+1, B=E(m), S_i=E(mi), R=E(m(n+1)).
Here B_a and B_b mean literal substitution in their finite terms. No function symbol for a or b is introduced.

For i<=n, Pair(i,x,p) gives p<=Pi(i,x)<=Q. Therefore Bnd_b and Mon_b bound every needed b-value by D. Also T<B by E(T+1)>=T+2.

Define Prefix(n,x,j,C) as:
  C<S_(j+1);
  exists u<=A (G_a(x,u) AND Dig(m,C,0,u));
  forall i<=j exists u<B (Dig(m,C,i,u) AND u<=A+iD);
  forall i<j exists u<B exists v<B exists p<=Q exists z<=D
    (Dig(m,C,i,u) AND Dig(m,C,i+1,v) AND
     Pair(i,x,p) AND G_b(p,z) AND v=u+z).
The conjunction is a fixed nesting order. Every displayed quantifier is bounded; all component graphs are expanded. In particular j and n are numbers quantified in the theory, not metatheoretic iteration counts.

Define
  Sum(n,x,y) := y<=T AND exists C<R
                (Prefix(n,x,n,C) AND Dig(m,C,n,y)).

The exact bounded induction body is
  theta(j) := j<=n -> exists C<R Prefix(n,x,j,C).
R depends only on the fixed parameters n,x and is unchanged throughout this induction.

Base. T_a supplies u<=A with G_a(x,u). Set C=u. Then C<B=S_1<=R; Dig(m,C,0,u) uses q=r=0. The growth clause at i=0 is u<=A; there is no i<0 recurrence. Thus theta(0).

Step. Assume theta(j). To prove theta(Sj), assume Sj<=n, implying j<=n. Obtain C<R and Prefix at j. Its growth clause supplies the jth digit u<=A+jD. Pair totality supplies p for (j,x), with p<=Q. T_b supplies z<=B_b(p)<=D. Let v=u+z and C'=C+v S_(j+1). Then v<=A+(j+1)D<=T<B. The append lemma gives C'<S_(j+2)<=R, the new digit, and preservation of every old digit. The initial clause uses the same initial witness. Split an arbitrary i<=j+1 into i<=j or i=j+1 for the growth clause. Split arbitrary i<j+1 into i<j or i=j for recurrence. The new recurrence has precisely witnesses u,v,p,z. Each existential bound is already proved. Discharge the guard Sj<=n and theta(j), then GEN j. No induction hypothesis is used outside its stated j<=n guard.

Emit the literal inductionSchema for theta and two MPs. Instantiate its universal conclusion at n. The final growth clause supplies y<=A+nD and the last Dig, hence Sum(n,x,y). This proves totality of the binary graph, including n=0 and all-zero traces.

## 6. Cross-radix uniqueness and the two SUM equations

Different n may produce different m,B,R. The following scheme compares prefixes without equating those parameters.

Under fixed hypotheses Prefix(n,x,j,C) and Prefix(n',x,k,C'), use bounded induction in i on
  eta(i) :=
   (i<=j AND i<=k) ->
     forall u<B forall v<B'
       ((Dig(m,C,i,u) AND Dig(m',C',i,v))->u=v).

B',m' use n',x and the same two child packets. Every variable bound is an old term independent of that variable. The prefix hypotheses are free of i; they remain fixed temporary assumptions during induction and are discharged only afterward.

Base. Both initial clauses supply G_a(x,...) witnesses. U_a equates them. Digit uniqueness equates these witnesses to the arbitrary u,v in eta.

Step. If i+1 is within both lengths, each recurrence supplies the ith and (i+1)st digits, a Pair(i,x,...) witness, and its G_b summand. The induction hypothesis equates the preceding digits. Pair uniqueness identifies the two summand inputs; U_b plus equality substitution identifies the summands. Arithmetic congruence equates their sums. Digit uniqueness equates the arbitrary next u,v to these sums. The successor guard implies the preceding guard, so no unguarded eta is needed.

After the bounded-induction inference, discharge both prefix hypotheses. This yields a closed cross-radix theorem schema. At n=n',i=n it proves uniqueness of Sum.

At n=0 the initial clause and digit uniqueness identify the output with the G_a value. At n+1, take the actual Sum trace at n+1 and a separately supplied trace at n (the latter from the just-proved totality). Cross-radix agreement at i=n identifies the preceding output digit. The last recurrence then gives:
  if Sum(n,x,u), Pair(n,x,p), G_b(p,z), then Sum(n+1,x,u+z).
Conversely any output at n+1 is u+z for these unique values. The proof uses the last recurrence of the longer trace and uniqueness; it does not append using the old radix and pretend it is the new radix.

Both equations are therefore closed ordinary theorems in the original language. Their proof has one bounded induction matrix eta, not an iteration through n examples.

## 7. Unary SUM packet

For c=SUM(a,b)=4 pair(a,b)+2 define
  B_c(t)=B_a(t)+t B_b(Pi(t,t));
  G_c(t,y) := y<=B_c(t) AND
    exists n<=t exists x<=t (Pair(n,x,t) AND Sum(n,x,y)).

Pair's bounded inverse yields n,x<=t. Mon_a,Mon_b and Pi's monotonicity show
  B_a(x)+n B_b(Pi(n,x))<=B_c(t).
Binary Sum totality therefore gives T_c. Pair inverse uniqueness and Sum uniqueness give U_c. Mon_c follows from monotonicity of its displayed old-language term. Bnd_c is its outer conjunct.

The View law for G_c is the right side with the outer y bound omitted, paid by the displayed inequality. It yields exact raw equations:
  SUM(a,b) composed P(Z,J) = a;
  SUM(a,b) composed P(C(S,L),R)
       = ADD composed P(SUM(a,b),b).
The subsequent nineteen-rule packet spells these as equality of graph values, without introducing whole-function equality axioms.

## 8. Why these are finite primitive-proof printers

Each base/construction case contains a fixed number of graph holes, local variables, hypotheses, induction matrices and applications of earlier theorem roots. The only recursive calls are retrieval of packets for the two smaller raw child codes. The proof of theta and eta has fixed schematic length: quantifiers such as forall i<=j are handled by one arbitrary i, guard reasoning, then GEN/exportImp, not by enumerating i.

Every use of a component graph is either a literal formula hole, an instance of its earlier T/U/Bnd/Mon root, or a Leibniz equality replacement. Its represented function is never run. The fresh-label procedure and literal substitution checks are those of the foundation. Before emitting inductionSchema the compiler expands every abbreviation and generates the frozen structural Bounded certificate. theta, eta, and all foundation induction bodies meet that grammar.

After expansion, finite skeleton instantiation and fixed-depth assumption discharge have size/time bounded by a fixed polynomial in the earlier bank and supplied formulas. A choice of that polynomial can be computed from the finite skeletons; its degree is independent of raw codes, graph depth, n and the values of any terms. The global code-indexed scheduler and fixed-height elementary bound are supplied by NINETEEN-RULES-AND-PRINTER.md. No claim of a polynomial *global* reverse translation is made here.
