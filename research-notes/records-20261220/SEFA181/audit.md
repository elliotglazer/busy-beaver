# Independent audit of Scaled.tex and SEFA181

I found no blocking gap in the scaled exponent, case rules, ground translation or the stated division between EFA and SEFA. The conclusion is conditional on the cited controller lemmas and their syntactic proof conventions. This review checks the mathematical argument and the supplied finite computations. It is not a formal verification of the proof printers.

The audited source is [Scaled.tex](Scaled.tex) at SHA-256 `7c8981a1c86179c6d689f8433bc85397ba84576166dcd258ba8d22ac79f357e3`. The table digest is `b7065eefaa410b734e30380d0225fd2213799b3c248465281c1704511696d13f`.

## Cases and shifted sums

- The offsets in \(C,H,R\) are literal raw increments. The six guarded constructor ranges partition the remaining positive labels after \(1,2,3\) are reserved. In particular \(H_0=3\) and \(R_0=2\) are never used as such. Only the base uses \(T_0=0\), legitimately yielding \(F(0,b)=b\). For the forward interpretation the direct sum formula for \(J_c\) uses the earlier map \(c\). The later \(T_{J_c}\) uses that same sum. Even off pairs, defining \(J_c(x)=V_c(x)+c(x)\) verifies row 10. The case rule at \(J_c\) therefore yields the shifted sum with initial value \(b\) and summands at \(0,\ldots,n-1\).
- In the reverse direction the only unguarded left point that can vanish is row 4. Replacing \(b\) by \(T_1[P(b,0)]\) before transport works at zero. The temporary map \(r_x\) gives \(r_x[P(x,v)]=v\) just by the diagonal. Thus \(p(Sv)=v\) needs no projection theorem or assumption on \(p(0)\). In the two exhaustion equalizers the second slot of the jump is fixed. The positive branch has \(s(t)=0\), which exposes the two first slots \(t,Sp(t)\). The adjustment at zero occurs only after the discriminator is available.
- The three-value test \(n\) has values \(x,y,z,z,\ldots\) by one case step followed by a jump. With \(z=x\), a successor gate point forces \(x=y\) by the diagonal. Once \(D(x,y,y)=x\) is unconditional, the three gate positions \(0,S0,S(Sv)\) give respectively \(D(x,y,z)=x\), \(x=y\), and \(x=y=z\). None needs congruence of label constructors. In the conditional \(D(D(x,y,a),D(x,y,b),b)\), the subcase \(x=y,\ a=b\) returns \(b=a\) correctly.
- With \(x+y=F(y,x)\), row 10 adds on the left until commutativity is proved. The first projection only requires \(F(w,0)=w\) before that step. The multiplication shift uses \(p(y)\) only for \(y\ne0\), so the sequence at \(y=0,1,2\) starts \(0,x,2x\). The order test has its first hit at \(j=a\), excluded at bound \(a\) and included at \(Sa\). The witness lemma then uses monotonicity and the failure of the gate test at \(Sh\). The implication \(Sh\le n\Rightarrow h<n\) is exactly the successor law, also excluding a false witness at \(n=0\).

## Scaled exponential

Write \(A=S\circ B\) and \(d=A(0)>0\). Row 12 gives \(A(Sx)=2A(x)\) without any normalization. For \(j=dn+r\) with \(0\le r<d\), one has \(dn<Sj\le d(Sn)\). The only possible positive multiple hit is \(d(Sn)\), occurring at \(Sr=d\). The witness \(u=n\) is allowed because \(n\le dn\le j\). This includes \(n=0\), and with \(d=1\) it includes every input. Thus \(H(dn)=n\) by bounded induction. No division operation or totality of exponentiation is used in forming \(H\).

The invariant \(dX(x)=A(x)\) for \(X=H\circ A\) starts at \(X(0)=1\). Its step gives \(X(Sx)=2X(x)\). Row 9 now gives
\[
  S(G(Sx))=2dX(Gx)\ge X(Gx)+1
\]
since \(d,X(Gx)\ge1\). Thus \(G(Sx)\ge2^{Gx}\) even at \(Gx=0,d=1\). The prefix bound uses \(v_i\le G(i+1)\), starting at \(1\le G(1)\). For \(i<n\) the largest next index is \(i+2\le n+1\). At \(n=0\) one digit suffices. Only the interpretation into ordinary proofs chooses \(G(0)=0\).

## Metatheory

1. In §3 the majorant \(u+(u+1)A(\pi(u,u)+u+1)\) covers \(n\le u\) summands and the additional \(c(x)\) in \(J_c\). A graph for the change-point test has all earlier parameters fixed. Eliminating the arbitrary written bounded induction instance in the tower language requires only a separately printed finite chain of tower calls. One can use the bounded matrix \(i\le n\Rightarrow\varphi^Y(i)\) so a step at \(i=n\) never needs a bound at \(n+1\). The printer copies formulas and proof lines without evaluating that chain. This supports the elementary forward implication.
2. The Skolem witnesses in §6 use gate points at the actual raw representatives. Equality for the old arithmetic symbols is covered by fixed-label congruence. The fresh witnesses have no congruence axioms in the pure refutation. The compiled and literal bound terms are interchanged only in point arguments, never inside a changing gate label. This distinction is necessary.
3. In §7 a subsidiary merge sees subtrees of its two inputs up to renaming. Substitution on return uses a term already in those inputs. Hence the length recurrence per merge remains elementary, with height measured independently of term length. A fixed number of exponential levels bounds one rank pass. At most \(s+1\) rank passes fit a single tower of height linear in the starting tree size \(s\), with slack for the initial tree and history coding. This is where SEFA supplies a common bound. The paper makes no EFA claim for this reverse implication.
4. The fixed internal proof of divergence implying consistency suffices for the proof of numerical nonprovability in EFA plus consistency. Excluding a proof of the false halting sentence by soundness separately uses arithmetic 1-consistency.

## Finite checks

I verified the supplied digest list and ran `python -B -S verify.py`. The 430128-step cut, state 99, 2998 sites, 202816 positivity tuples, 4398 merged phases, 333 maximum span and 130 initial nips agree. The 13-row clearing, promotion, row and detachment costs are \(27,14,m+42,29\). With at most \(2x\) blocks, the per-epoch estimate \(7(27x+1)+240(2x)\) stays below the stated horizon budget.

I independently parsed the thirteen words from right to left, checked disjointness of 8512 guarded labels with parameters through 64, and tested all three gate cases on small values. Further checks covered 4225 order/product pairs, 49152 sum prefixes, 19200 potential hits for scales 1 through 24, and 1560 shifted doubling steps with incoming \(G\) from 0 through 64. These finite tests provide regression evidence only.
