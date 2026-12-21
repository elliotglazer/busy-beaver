# Logical audit of the 146-state PRA candidate

The two changed rows preserve both directions of the PRA argument. Write $A_{146}$ for derivability of $2$ in the nine-row system below, starting from $0$ and detaching $y$ from $x,E(x,y)$. With ordinary first-order PRA, explicit primitive recursive descriptions, quantifier-free induction with parameters and unrestricted cuts, the logical result is

$$
\mathrm{EFA}\vdash \neg A_{146}\ \longleftrightarrow\ \mathrm{Con}(\mathrm{PRA}).
$$

This review uses the unchanged syntactic and finite-diagram results of [PRA147 §§3–5](https://github.com/elliotglazer/busy-beaver/blob/6993a91b098d4bf5f048a7101c46d5960abc83ec/research-notes/records-20261220/PRA147/paper.tex) and [LT164 §§2,4–6](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164.tex), including the unrestricted-cut dispatcher cited there. A separate controller proof must show in EFA that the candidate halts exactly on $A_{146}$. The logical argument uses no assumption about a search run beyond that interface.

## Literal comparison

The intermediate program is in [PRA146.zip](PRA146.zip). The final [paper](PRA145.pdf) and [controller review](audit.md) apply the renumbering of the first six rules. The SHA-256 digests here use the intermediate order.

| File | Digest |
| --- | --- |
| `word.txt` | `630cec9d2eded9cbf5f87ba70a4e01a02abfd4bf2d7a8e67621ac88f9190fc15` |
| `machine.tm` | `d38a4f8100965d4dfc0aae791554dff9209ef6dc56b89d6d35446138187a4867` |
| PRA147 `word.txt` | `add85909e8da34ac1d612175743b706bec68c21831b42d8becbe50c0f4a6396e` |

I parsed all nine postfix words independently from the right, treating `+` as unary successor and `*` as $I$ in written order. The lengths are $22,30,12,10,16,11,11,13,15$, totaling $140$. Only the following two rows differ from the archived words.

| Row | PRA147 | Candidate |
| --- | --- | --- |
| 2 | `ZCZ**C*ZC*ZCZ**Z+*C*BC**+*+Z**` | `ZCZ**C*ZCZ**Z+*C*ZC*BC**+*+Z**` |
| 4 | `BZ*+AZ**B*` | `BZ*+CZ**B*` |

Use $I(x,y)=(x+y)(x+y+1)+2x$ and $E(x,y)=I(x,y)+1$. An equality edge $x\doteq y$ has code $I(x,y)$, and $x\to y$ has code $E(x,y)$. As point and label constructors put

$$
\begin{aligned}
 f[x]&=I(x,f), & P(x,y)&=E(x,y), & Sx&=1[x],\\
 C(c,a)&=I(a,c), & Z(a,c)&=E(a,c), & H_c&=E(0,c),\\
 T_c&=I(c,0), & h&=T_c[0], & L(x)&=c[x],\\
 N(x)&=T_c[P(b,x)], & D'(x,y,z)&=0[P(y,P(x,z))].
\end{aligned}
$$

Raw $c>0$ in every row. Only row 9 also requires $a>0$. The decoded expressions were checked against these nine target trees.

$$
\begin{array}{rl}
1 & N(Sa)\doteq L(N(a))\\
2 & L(h)\doteq D'(L(0),L(Sh),L(b))\\
3 & c\doteq b\to a[c]\doteq a[b]\\
4 & T_c[P(b,0)]\doteq b\\
5 & c\doteq a\to P(b,a)\doteq H_c[b]\\
6 & C(c,a)[b]\doteq L(a[b])\\
7 & b\doteq D'(a,a,b)\\
8 & c\doteq b\to(c\doteq a\to b\doteq a)\\
9 & P(a[b],c[b])\doteq Z(a,c)[b].
\end{array}
$$

Row 2 exchanges the first two point arguments in the raw nested pair. Row 7 has coincident arguments there, so its word survives unchanged. Row 4 loses exactly the old instance family at iterator index zero, since its unused $a$ can now be arbitrary while $c$ ranges over all positive names. No other variable permutation or direction reversal appears. The last word still contains `C`. The controller must discard the last row at $a=0$ and retain row 4 even at that boundary.

## From an alarm to a PRA refutation

Keep the PRA147 point reading $\widehat P(u,v)=E(u,v)$ on interpreted numbers, and change the primitive recursive map $g$ assigned to raw label zero. Use

$$
g(\widehat P(u,0))=u,\qquad
g(\widehat P(u,\widehat P(v,w)))=
\begin{cases}
 w & u=v,\\
 v & u\ne v.
\end{cases}
$$

Use zero elsewhere. The first branch is optional because the new row 4 never uses $T_0$. It is compatible with the second branch since $\widehat P$ is positive and injective. Both decoders are bounded, $g(0)=0$, and $D'(x,y,z)$ now returns $z$ on equality and **$x$ otherwise**. Keeping the old unequal branch $u$ would break the proof already at label $1$. For $L$ successor, that branch would give $h+2$ in row 2 while the left side is $h+1$.

For each positive $c$, $T_c$ iterates the prior map $L$ on pair inputs and has a fresh value $w_c$ on input zero. If $L$ is constant take $w_c=0$. Otherwise quantifier-free induction on $L(t)=L(0)$ by contraposition supplies $L(w_c)=L(0)\ne L(Sw_c)$. With the corrected $g$ this proves the gate for all $b$ simultaneously. The proof uses a parameter, with reverse existential cuts after the numerical derivation has been interpreted. It does not compute a choice function. Rows 1 and 4 use only pair inputs, row 7 uses the diagonal, and the other rows follow by the original map definitions and equality. The alarm is $0=\widehat P(0,0)$.

The dependency order on raw names and the fixed templates of PRA147 §3 remain valid. Changing one decoder branch has constant syntactic cost and no effect on the dependency order. EFA can print the PRA proof using the same elementary bounds on written descriptions and cuts, including for internally coded input proofs. It need never evaluate the represented maps. Thus $A_{146}\to\neg\mathrm{Con}(\mathrm{PRA})$ in EFA.

As a finite regression check, decoding $\widehat P(y,\widehat P(x,z))$ independently for $0\le x,y,z<32$ gave the required result in all $32{,}768$ cases. The old unequal branch failed in all $31{,}744$ off-diagonal cases.

## From no alarm to ordinary consistency

Write $x R y$ for derivability of $I(x,y)$. Certify $x\simeq y$ by a positive $p$ with $p R x$ and $p R y$. Row 8 gives the edge $x R y$. All the base uses have positive iterator labels, as follows.

1. Set $V(x)=T_1[P(x,0)]>0$ and $e=V(0)$. Row 4 at $c=1$ gives $V(x)R x$, hence reflexivity for every $x$ by row 8. Each positive-source edge therefore yields a certificate and a reverse edge. For $\eta(x)=T_1[H_e[x]]$, row 5 using $e R 0$ gives $P(x,0)R H_e[x]$. Reversal, row 3 and chaining at $V(x)>0$ give $\eta(x)R x$. A certificate for $x\simeq y$ lifts by row 3 on the two arms, first at $H_e$ and then at $T_1$, to $\eta(x)R\eta(y)$. The latter edge gives $\eta(x)R y$ by reversal and row 8 at $\eta(y)$. Thus one chains certificates through zero by chaining the lifted edges through a positive intermediary.
2. Row 3 on a positive common source works even for label zero since $I(p,0)>0$ for $p>0$. Row 5 on the two arms gives pairing in the second coordinate via a common section. For the first coordinate use that section with parameter $V(y)$ for the fixed $y$. Row 7 with $V(b)$ as source and transport in its point arguments gives the diagonal even at $b=0$. Row 2 has positive source, and so does row 6 including $a=b=0$.
3. Keep the labels
$$
 i=C(T_1,H_e),\qquad d=C(i,0),\qquad
 K_y=C(d,Z(i,H_{V(y)})),\qquad
 \ell=T_i,\qquad r=C(d,Z(\ell,i)).
$$
   The identity $i$ uses row 4 only at $1$. The positive alias $d$ acts as raw map zero by row 6 with **second** label zero. This use of zero survives the change to row 4. The constant $K_y$ returns $D'(x,x,y)=y$. All pointwise pairings here use two positive labels. In general the new pointwise realization of $D'(A[t],B[t],W[t])$ is
$$
 C(d,Z(B,Z(A,W))).
$$
   Each such label has its own gate witness $T_c[0]$. No congruence in a label argument or identification of witnesses for distinct labels is used.
4. With the unchanged $r$ one now has
$$
 r[P(x,z)]\simeq 0[P(\ell[P(x,z)],P(x,z))]
       = D'(x,\ell[P(x,z)],z).
$$
   In particular for $z=0,S0$ the iteration base at $c=i>0$ and one step give $\ell[P(x,z)]\simeq x$, hence $r[P(x,z)]\simeq z$ by the diagonal alone. This gives the local projections for the delayed-bit argument before general projections are available.
5. For the jump $B_{ab}(t)=T_{K_b}[P(a,t)]$ the base uses $K_b>0$. The swap and separation iterations use represented positive labels as well. Their gates in LT164 §§5.2–5.3 only need the displayed pointwise realization, the diagonal, the local projections and the same witness for each fixed label as its final argument varies. They give the equalizer, binary choice discharge, $D'(x,y,y)\simeq x$, both general projections and the single split $x\simeq y$ or $D'(x,y,z)\simeq x$. The final split is derived here. Assuming an off-diagonal law at the start of this direction would be circular.

Thus PRA147 §4 applies after the change of abbreviation for $D'$. The finite theory uses the same abstract discriminator laws. Its arithmetic proof of successor injectivity via $W(n)$, recursion by iteration on pairs, and the fixed gate for the induction-witness update in PRA147 §5 all use positive iterator labels. They give the same finite ground-list translation. Replacing a pointwise constructor by the new one changes only a constant number of nodes per inference. A raw constructor at most doubles the previous bit length up to an additive constant. The finite splitting and proof graph bounds of LT164 §6.2 still have fixed exponential height.

The last passage to ordinary proof codes uses LT164 §6.3 and its cited dispatcher theorem with empty oracle signature. It retains cuts in the input, specializes the fixed ground templates for a free binary evaluator to the written finite signature, and prints the bad-assignment term without evaluating it. This is the step that upgrades finite ground consistency to $\mathrm{Con}(\mathrm{PRA})$ in EFA. No new cut-elimination hypothesis is introduced by either row change.

## Numerical consequence conditional on the controller

Let $\mathrm{Div}$ be divergence of the exact table above. Given $\mathrm{EFA}\vdash\mathrm{Div}\leftrightarrow\neg A_{146}$, the two arguments prove $\mathrm{EFA}\vdash\mathrm{Div}\leftrightarrow\mathrm{Con}(\mathrm{PRA})$. In particular PRA has a fixed proof of $\mathrm{Div}\to\mathrm{Con}(\mathrm{PRA})$ by the primitive recursive tests for bounded arithmetic. Outside, EFA with ordinary consistency supplies divergence. For $n\ge146$, pad by $n-146$ states. Print in PRA the verified nonhalting prefix through $b$ steps. A PRA proof of the numerical upper bound would then yield a PRA proof of divergence by determinism, hence one of its own consistency. The elementary proof operations of LT164 §2 convert this last proof into a PRA contradiction. Thus

$$
\mathrm{EFA}+\mathrm{Con}(\mathrm{PRA})\vdash
\forall n\ge146\ \forall b\ 
\neg\mathrm{Pr}_{\mathrm{PRA}}\bigl(\ulcorner \mathrm{BB}(\dot n)\le\dot b\urcorner\bigr).
$$

This excludes numerical values as well. The argument does not assert that ordinary consistency rules out a PRA proof of a false existential halting claim.
