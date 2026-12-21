# Independent audit of PRA146

21 December 2026. This checks the intermediate [PRA146](PRA146.zip) before the [row permutation](audit.md). I compared it with the PRA147 manuscript (SHA-256 3d2bce3fc7ab576b9b94f8bc07a694ec0abcc15459ce3ae35325436d7c724f0b), LT164 §§5–6 and the finite controller checks.

**Verdict.** The numerical proof carries over with the discriminator below. I found no additional consistency assumption. Write $H$ for blank halting and $A$ for a derivation of $2$. The intended conclusions are
$$
 \mathrm{EFA}\vdash H\leftrightarrow A\leftrightarrow
 \neg\operatorname{Con}(\mathrm{PRA}),\qquad
 \mathrm{EFA}+\operatorname{Con}(S)\vdash
 \forall n\ge146\ \forall b\ \neg\operatorname{Pr}_S
    (\ulcorner\mathrm{UB}(\dot n,\dot b)\urcorner)
$$
separately for $S=\mathrm{PRA},I\Sigma_1,\mathrm{RCA}_0,\mathrm{WKL}_0$. Here PRA is first-order primitive recursive arithmetic with written descriptions, quantifier-free induction with parameters and ordinary cuts. The two second-order systems use their usual two-sorted proof systems and number arithmetic. The exclusion concerns numerical upper bounds and thus numerical exact values.

## Necessary changes from PRA147

My reverse parser matched all nine expected expressions. Only rows 2 and 4 changed. Put $P(x,y)=I(x,y)+1$, $f[x]=I(x,f)$, $T_c=I(c,0)$, $h=T_c[0]$, $L(x)=c[x]$, $Sx=1[x]$ and
$$
 D(x,y,z)=0[P(y,P(x,z))].
$$
The new rows say $L(h)\doteq D(L(0),L(Sh),L(b))$ and $T_c[P(b,0)]\doteq b$, both with $c>0$. Only row 9 also requires $a>0$.

* In the PRA printer, map zero must return the **inner first coordinate** on a mismatch. Set $g(P(u,P(v,z)))=z$ if $u=v$ and $v$ otherwise. Use $g(0)=0$ and default zero elsewhere. One may retain $g(P(u,0))=u$ since its inputs are disjoint. The old outer-coordinate fallback fails already at $L=S$, where the gate would force $w+1=w+2$ for every witness $w$. With the new fallback, use zero for a constant map and otherwise a witness $L(w)=L(0)\ne L(Sw)$ by contraposition of quantifier-free induction. It works for every $b$. Zero is outside the range of $P$, so setting $T_c(0)=w$ preserves both iterator equations. In order $c<T_c<h$ the defining descriptions use only earlier choices. Existential cuts in reverse order discharge those choices without evaluating arbitrary recursions.
* For a pointwise discriminator on positive labels $X,Y,Z'$ use $C(d,Z(Y,Z(X,Z')))$, with $d=C(i,0)$ the positive alias of zero. Diagonal expressions agree with the old convention. Keep $\ell=T_i$ and $r=C(d,Z(\ell,i))$. Now $r[P(a,j)]=D(a,\ell[P(a,j)],j)$. The diagonal suffices first for $j=0,S0$ and later for all $j$.
* Row 4 has lost the zero iterator label. Every required base uses a positive label. In particular $V(x)=T_1[P(x,0)]$ gives a positive source for every $x$, including raw zero. With $e=V(0)$, row 5 gives $P(x,0)\,R\,H_e[x]$. Reverse at the positive source and apply $T_1$ to obtain $\eta(x)\,R\,V(x)$, where $\eta(x)=T_1[H_e[x]]>0$. Thus $\eta(x)\,R\,x$. Lifting both arms of a common-source certificate through these two actions proves transitivity even across zero. Row 7 at $b=0$ follows by transport from $V(0)$. Row 6 at $a=b=0$ still has positive source. All jump, projection and recursion labels are positive. No point equality changes a label.

## Proof codes and theory transfers

The equalizer, bit discharge and discriminator split in LT164 §5 use the diagonal, pointwise operations, jumps and a fixed gate point for all final inputs. The changed rows supply these same identities. The jump from $0$ to raw $1$ sends a collapse $0=S0$ to the alarm $0=1$. The successor-injectivity argument of PRA147 using the pair iterator is unchanged.

For recursion on an arbitrary model of the finite core, explicitly induct on the stronger invariant
$$
 V(e,n)=P(P(e,n),r[V(e,n)]).
$$
The initial state and update are actual pairs. The left-projection identity alone would not license the substitution into the step label on a possibly non-pair input. This is the full invariant in LT164 §6.1. Use the fixed dispatcher theorem with the free binary evaluator, specialize to the finite written signature, and print the bad-assignment term without evaluating it. This retains ordinary cuts on the variable input. The elementary bound depends on fixed templates and the finite proof diagrams.

Externally, elementary translation of PRA refutations to $I\Sigma_1$ by existential computation traces gives $\operatorname{Con}(S)\to\operatorname{Con}(\mathrm{PRA})$ for each listed $S$. Internally use [Simpson §4 on the Friedman–Sieg reduction](https://sgslogic.net/t20/papers/hilbert/node4.html), applied to contradiction, to obtain one fixed $S$ proof of $\neg H\to\operatorname{Con}(S)$. Only this fixed proof enters the elementary padding, finite survival and second incompleteness argument. The primitive recursive reduction is not being charged as an elementary operation on arbitrary proofs. No conclusion for all four systems from the single external assumption $\operatorname{Con}(\mathrm{PRA})$ is needed or asserted.

## Replayed data

The literal machine and LF word SHA-256 digests are

~~~
d38a4f8100965d4dfc0aae791554dff9209ef6dc56b89d6d35446138187a4867
630cec9d2eded9cbf5f87ba70a4e01a02abfd4bf2d7a8e67621ac88f9190fc15
~~~

Both independent PRA147 traversals passed on these files at 433,098 moves. The state is 127, head −10, with 579 ones. There are 292 transitions, one halt edge at $(44,0)$, 140 symbols, 88 retained outputs with minimum 342, 13 file identities and 2,044 windows. The traversals give 3,006 and 2,808 phases, the latter covering 140,160 positivity tuples. Maximum span is 351. Replace the final time estimate of ControllerTransfer by $433098+(Z^2+1)(351+352\cdot2^{16}Z^6)\le Z^{12}$ at its stated large bound. I also checked 32,768 swapped-discriminator triples. The unbounded proof remains a mathematical audit with the cited dispatcher and controller lemmas as inputs.
