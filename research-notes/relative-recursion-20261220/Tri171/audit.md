# Audit of the uniform ternary recursion in 171 states

20 December 2026

I checked *A 171-state Busy Beaver bound for reflection over a union of finite stages* against the literal table and word below. I found no blocking change in passing from the nine-row arithmetic calculus to these eleven rows. The controller and finite-diagram arguments specialize to

$$
 \mathsf{EFA}\vdash
 \mathrm{Div}_{171}\ \longleftrightarrow\ \neg\mathsf{Alarm}\
 \longleftrightarrow\ \mathrm{Con}(P_G),
$$

where $P_G$ is primitive recursive arithmetic relative to the single ternary function $G$, with quantifier-free induction in that language and **free positive-stage axes**. The proof uses the finite-diagram and dispatcher arguments of the PRA companion, §§3–5, and [LT164, §§4–6](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164.pdf). The finite checks below identify the instance. Universal assertions are paper arguments.

| File | SHA-256 |
| --- | --- |
| machine.tm | `8cba05485050a3a73a3dd6a37fd7c6a8c00d7ebf5c839f87d3a0c514d5c12c48` |
| word.txt | `58500b14fed4d9c14ff4f67f92145e8928fdaf1d37c6baaeac56fb8ec7a026fe` |

## Labels and equations

Let $I(x,y)=(x+y)(x+y+1)+2x$, $P(x,y)=I(x,y)+1$ and $f[x]=I(x,f)$. Point values, maps named by labels, and formula readings are separate. In the interpretation into $P_G$, write $\pi$ for the numerical pair given by $P$ on interpreted values.

* The positive even labels split into $C(c,a)=I(c,a)$ for $c>0$ and $T_c=I(0,c)$ for $c>0$. The former acts by $c\circ a$, including $a=0$. The latter iterates $c$ on pairs and can take the gate witness at zero independently of every iteration equation. In particular $T_1$ is raw two. In formula position two is still the alarm $I(0,1)$ asserting $0=\pi(0,0)$.
* Among odd labels, $1$ is successor, $P(0,c)$ for $c>0$ is section, and $P(a,c)$ for $a,c>0$ pairs two map outputs. Label $5=P(1,0)$ lies outside all three classes. Give it value $G_n(i,j)$ on $\pi(j,\pi(i,n))$ and zero off that range. The two projections at each decode are primitive recursive. This is one fixed oracle call. Its point reading as an odd code is independent of this map assignment.
* Map zero returns $x$ on $\pi(x,0)$ and returns $z$ if $x=y$, otherwise $x$, on $\pi(y,\pi(x,z))$. The domains are disjoint and it returns zero elsewhere. Thus $T_0=0$ satisfies row 1 and the gate uses $D(x,y,z)=0[P(y,P(x,z))]$. For a nonconstant map $L$, quantifier-free induction by contraposition supplies $w$ with $L(w)=L(0)\ne L(Sw)$. For a constant map take zero. In either case $T_c[0]=w$ satisfies row 7 for every last argument. Choices are made once per label in increasing raw dependency order and discharged in reverse.

Reading the second word from the end gives, with $t=G_{Sa}(Sc,b)$ and $u=G_{Sa}(c,t)$,

$$
 G_{Sa}(Sc,Sb)=G_a(Sb,S(Su)).
$$

Row 4 reads $T_1[P(b,a)]=G_0(a,b)$. Rows 1 and 3 identify the left side with $b+a$, and commutativity gives $a+b$. These are exactly the two oracle laws. No condition on $G_n(i,0)$ or $G_n(0,j)$ for $n>0$ has been introduced. All definitions in the proof printer are relative primitive recursive descriptions with earlier witness parameters. Printing them requires no evaluation of the oracle.

## Positive representatives and the reverse interpretation

Write $x\,R\,y$ for derivability of $I(x,y)$. Set $V(x)=T_1[P(x,0)]>0$, giving $V(x)\,R\,x$ by row 1. The common-source rule is row 6, action is row 8 and section is row 9. In its new orientation row 9 directly gives $H_{V(0)}[x]\,R\,P(x,0)$, where $H_c=P(0,c)$. Both sides are positive, so lifting by $T_1$ gives the usual positive intermediate $\eta(x)=T_1[H_{V(0)}[x]]$. This recovers transitivity through raw zero. The only unconditional left name that can vanish is $b$ in row 5. Use $V(b)$ there and transport the last argument at fixed label zero.

For unrestricted point $x$ in place of the guarded $c$ in row 2, instantiate $c=V(x)$ and transport by point congruence through $S$, pairing and the fixed map five. In that row $c$ is always a point. This reasoning does not require congruence of label constructors. For instance $V(0)=I(P(0,0),2)=14$ is raw positive and represents zero. Its meaning as a map is immaterial.

Keep $i=C(T_1,H_{V(0)})$, $d=C(i,0)$, $K_y=C(d,Z(i,H_{V(y)}))$, $\ell=T_i$, $r=C(d,Z(\ell,i))$, where $Z(a,c)=P(a,c)$. Pointwise $D$ on three positive labels $X,Y,Z_0$ is now $C(d,Z(Y,Z(X,Z_0)))$. In particular

$$
 r[P(a,j)]=D(a,\ell[P(a,j)],j).
$$

The diagonal suffices as soon as $\ell[P(a,j)]=a$, initially at $j=0,S0$. Hence the delayed-bit, discriminator and predecessor arguments retain their order of proof. All indicated paired-map labels are positive. On left-associated input $s=P(P(P(0,n),a),b)$, the oracle is represented by the fixed map
$C(5,Z(r,Z(C(r,\ell),C(r,C(\ell,\ell)))))$.
The three projections give $b,a,n$ in that order. Thus the finite ground compilation needs only fixed additional templates for the two oracle equations. The ordinary dispatcher works with this single ternary symbol by numbering it with arity three.

## Controller and scope

The standalone `python -B -S check.py` reconstructed 187, 184 and finally 171 working states. I also parsed the words in reverse against independent target trees. Their lengths are $10,78,22,23,11,13,30,12,16,11,15$. The swapped decoder passed 32,768 tests on triples. The two assembled instruction graphs are isomorphic on all 3,083 sites, preserving register and ordered branches. Entry is 48 in forward numbering and 3034 in backward numbering. First fetch is 16 and 3066 respectively. The two traversals give 4,223 and 4,525 phases with span at most 333. The former covers 207,888 positivity combinations. The 13 file identities match the earlier unary file proof.

At move 429,138 the state is 99 and head offset $-10$. Ten launch blocks give 110 outputs. The first 108 have minimum 28. The initial mode observes zero, then the 110 nips observe the 108 shifted outputs, the shifted header and six. Reset hides two. Rows 6, 8 and 9 are the only implication rows and have even antecedents. The final row contains $c$ and is the only row requiring $a>0$. The forced comparison discards the only possibly unlicensed output.

Use the eleven-row command counts from *ControllerTransfer*, §§2–4, in the [LT164 evidence archive](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164-evidence.zip). A sweep costs eleven commands, clearing 23 and promotion 12. A row costs $11(a+c)+36$ and detachment adds 25. These fit $128(d+2)2^{d+1}$ after unfolding a proof of code $d$. Use **243 stages per block** and allow 241 additional postfix entries. The partial header, ten blocks, initial comparison, installation and 110 nips fit the paper's 8,192 launch stages. An epoch at cursor $x$ takes at most $7(23x+1)+243(2x)=647x+7$ stages. Since $x\le2N$ through epoch $N$, the paper's $2^{16}(N+1)^2$ total stage bound follows. The occurrence, pointer and elementary trace estimates otherwise apply unchanged.

For the canonical ordinary theory $T_H=I\Sigma_1+\mathrm{Tot}(H)$ of the ternary hierarchy, the separate arithmetic comparison supplies $\mathrm{Con}(T_H)\to\mathrm{Con}(P_G)$ in EFA and the reverse implication in PRA. This suffices for the numerical upper-bound exclusion at $n\ge171$ from ordinary $\mathrm{Con}(T_H)$, since only a fixed internal $T_H$ proof of the reverse direction is needed.

The two **uniform** totality axioms for $H$ and $D$ are equivalent by the capped-table comparison. By Corollary 18 of *A single additional row for successive relative Ackermann recursions*, the resulting theory also has the presentation $S_*=I\Sigma_1+\rho(R_\omega)$, using the same universal computation predicate and indexed reflection axioms. The extra uniform axiom yields each numeral-stage axiom by instantiation. This gives no transfer from consistency of the finite-stage union alone. Exclusion of proofs of halting by soundness would use a further hypothesis.

The strictness argument of §4 has the required single total oracle. In $T_H$, the successor step for the cut of available relative descriptions uses existential prefix induction on traces of **ordinary primitive recursion** with that oracle. It never needs to derive a new hierarchy stage. Following [Pudlák, Corollary 6.4.1(1)](https://users.math.cas.cz/~pudlak/length.pdf#page=38) and the shortening argument of LT164 §7, the exponential initial segment retains a $T_H$ refutation but also a satisfying assignment to each of its ground lists for $P_H^\forall$. The assignment is small even if the evaluations producing it lie outside that segment. This gives $\mathsf{EFA}+\mathrm{Div}_{171}+\neg\mathrm{Con}(S_*)$ a model assuming $\mathrm{Con}(S_*)$. The numerical exclusion instead appends one fixed $S_*$ proof of $\mathrm{Div}_{171}\to\mathrm{Con}(S_*)$ to a proof produced from an alleged numerical bound and a verified finite prefix.
