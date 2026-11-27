Conditional pointed K seed, 2026-11-12

Status: mathematical candidate; source pricing is separate from physical allocation and from proof-search correctness. Accepted K214 source and table remain unchanged.

Let R be membership in a nonempty first-order structure and let Q(x,y) be any definable binary relation, with arbitrary fixed parameters. Define:
  Sub(u,y) := forall z (R(z,u) -> R(z,y)).
  Req_Q(u,C) := forall v (Q(u,v) -> exists w (Q(u,w) and R(w,C))).
  Cl_Q(C) := forall y (R(y,C) -> exists x (Q(x,y) and forall u (Sub(u,y) -> Req_Q(u,C)))).
The entire output-range clause exists x Q(x,y) is retained.

Proposed schema, for every Q and every A,B:
  exists C (Cl_Q(C) and (Q(A,B) -> R(B,C))).
The existential is unconditional. Moving it after the implication is not licensed.

Lower comparison with original K:
Fix Q,A. If Q(A,B) holds for some B, apply the proposed schema at this B. Its C contains B, so the same B witnesses Req_Q(A,C) for every premise Q(A,v). If no such B exists, apply the schema at any B in the nonempty domain, and Req_Q(A,C) is vacuous. Thus the proposal implies the full original seed schema. Q=false still forces an empty C by Cl_Q. The old KLowerRaw/KLowerQHyp/indiscernibility quotient interpretation then applies without a new set interpretation.

Upper comparison in ZF+V=L:
Use the exact construction in pinned KUpper222.seed_in_VL, but take the initial finite stage to contain B as well as A and every matrix parameter. Its closed reflecting stage T contains A,B and is transitive and closed under subsets of its members. Define C={y in T : exists x in T Q(x,y)}. Existing answer and subclosed lemmas prove Cl_Q(C) unchanged. If Q(A,B), A,B in T imply B in C directly. No additional reflection or closure property is required. Interpret L in an arbitrary ZF model as in the pinned upper bound. Therefore this is an upper consistency comparison with ZF, hence with ZFC via L.

Named negative syntax:
N(p)=p->F; I(p,q)=p->q; Q_i(p)=forall i p; M(i,j)=R(i,j).
A matrix m is independent of fresh c. Let a,b,c be pairwise distinct for the ordinary-role semantic reading.
  Sub(a,b,c)=Q_c I(M(c,a),M(c,b)).
  SR(b,c,m)=Q_b I(Q_b I(M(b,c),m),m).
  RR(a,b,c,m)=Q_a I(Sub(a,b,c),SR(b,c,m)).
  SC(a,b,c,m)=Q_b I(M(b,c),N(Q_a I(RR(a,b,c,m),m))).
  Point(b,c,m)=I(N(m),M(b,c)).
  NP(a,b,c,m)=Q_c I(SC(a,b,c,m),N(Point(b,c,m))).
The positive proposed seed is N(NP). Here the semantic relation Q(x,y) is the negation of the matrix's satisfaction under a=x,b=y. Only the outer initial SR of the previous safe seed is replaced. The SR within RR is unchanged.

The emitted bundle is unchanged except for NP:
  N(I(Delta(a,b,c),I(Vrel(a,b,c),NP(a,b,c,c)))).
The actual PA backend uses container-first R: M(i,j) is emitted R(j,i), and body-first numerical forall fields. Its Vrel stays the established PA-oriented R(a,b)->Q_c R(a,b), whose reversed instance supplies the K orientation. Delta, all logical heads, read schedule, guards c!=a and c!=b, and all source control flow stay unchanged.

Bindings and freshness:
For a!=b, outer free a=A,b=B selects the point; SC binds every occurrence of a,b internally as before. Changing the outer valuation at b leaves the extracted binary relation and SC unchanged. Private c is absent from the decoded matrix by the existing code-freshness bound, not by a new runtime test. Extra matrix variables are fixed parameters. The lower interpretation needs only roles0,1 and m=encode(not psi), which is >1 and fresh from0,1. The new code is measured with current PA constructors, never stale K215 codes.

Collision a=b=d, required because the machine guards only c!=a,b:
Let Q(y)=not Sat(m,e[d:=y]). Sub(d,d,c) is true. SR is independent of free d and says (exists y Q(y)) -> exists y (Q(y) and R(y,C)). RR reduces to SR. Thus SC(C) says that every member of C implies both exists y Q(y) and SR(C). If Q(e d) is false, choose C=empty; otherwise choose C={e d}. This proves every collision instance in the ZF/L upper model without a further guard. The lower comparison uses distinct roles.

Remaining obligations:
1. Independently audit the stated semantic implications and source binding.
2. For the no-G complete calculus, derive the needed old SafeSeed instances from proposed bundles syntactically, or rebuild atom stability directly. A semantic K implication alone does not justify the existing no-G Hilbert certificate before Tarski completeness is available. Root is investigating this dependency; no unconditional machine-equivalence claim is made here.
3. Allocate a candidate source into a literal table and verify the entire runtime and canonical startup against its precise source.
4. Formal proof port is not part of this small source-pricing experiment.
