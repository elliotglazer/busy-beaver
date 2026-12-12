# A direct PRA construction in 175 working states

The [transition table](machine.tm) starts with working label 0 on the zero two-way tape. The last working label is 174. Count the move entering 175 as the last move. SHA-256 of this literal is `a434b2b86e2622b364cf854321df8d86f7d3c7948da8106efc44dfeee6f14262`. Use ordinary first-order PRA with unrestricted cuts and the proof and flat-history conventions of [PRA235](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/machines/pra235/pra235/pra235.tex). Let $H_*$ denote existence of a halting history of this literal. The proposed direct reduction is

$$
\mathrm{PRA}\vdash H_*\ \leftrightarrow\ \neg\mathrm{Con}(\mathrm{PRA}).
$$

For each $T$ among PRA, $I\Sigma_1$, $\mathrm{RCA}_0$ and $\mathrm{WKL}_0$ we obtain, with the conservation inputs stated below,

$$
\mathrm{EFA}+\mathrm{Con}(T)\vdash
  \forall b\;\neg\mathrm{Prov}_T(\ulcorner\mathrm{BB}(175)=\dot b\urcorner).
$$

This is a paper argument with a finite certificate. It combines the Horn equational proof compiler from PRA235 with a new program for the [141-state PA engine](https://github.com/elliotglazer/busy-beaver/tree/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210). It does not use a consistency implication from PA or NF. The numerical claims for the other three theories require additional proof translations.

## The formulas

Write $K(x,y)=(x+y)(x+y+1)/2+y$, with projections $f,g$. Take

$$
 I(x,y)=3K(y,x)+3,\qquad
 E(x,y)=I(x,y)+2,\qquad
 J(x,y)=I(x,y)+4 .
$$

Formula position distinguishes equality $E$ and implication $I$ from term pairing $P(x,y)=I(x,y)$ and term composition $xy=I(y,x)+2$. Juxtaposition denotes composition with the outer function first, so composition reverses the encoded operands. The atoms $Z,L,S,R$ have codes $0,2,4,1$ respectively. They mean the zero map, left projection, successor and right projection. Every number is a term. In particular the first codes for pairing, composition and iteration are $3,5,7$ and each composite strictly exceeds its two arguments. Use the abbreviations $B=P(Z,R)$ and $U=P(SL,R)$.

Take the following rows with arbitrary term parameters, writing $=$ for $E$ and $\to$ for $I$.

| Row | Formula |
| --- | --- |
| 0 | $(ab)c=a(bc)$ |
| 1 | $Za=Z$ |
| 2 | $LP(a,b)=a$ |
| 3 | $RP(a,b)=b$ |
| 4 | $J(a,b)B=aR$ |
| 5 | $J(a,b)U=bJ(a,b)$ |
| 6 | $c=a\to(c=b\to a=b)$ |
| 7 | $a=b\to ac=bc$ |
| 8 | $a=b\to ca=cb$ |
| 9 | $La=b\to (Ra=c\to a=P(b,c))$ |
| 10 | $aB=bR\to(aU=ca\to a=J(b,c))$ |

The only inference is detachment. The [plan](plan.json) specifies row order and orientations. Its permutation value selects one of the six orders DHA, DAH, HDA, HAD, ADH, AHD of three registers for $a,b,c$ separately in each row. In mask `ori[k]` bit $j$ reverses the $j$-th equation from left counting from zero. Bit 3 swaps the two antecedents of a two-premise row afterwards. Row 6 has no reversal. The proof target and an auxiliary value are

$$
 F=E(L,S)=74,\qquad V=I(F,1)=8775 .
$$

The following facts justify the target and all these changes to PRA235.

* Row 2 in its original orientation and two detachments using row 6 give $a=a$ for any term $a$. Row 6 and reflexivity give symmetry, then transitivity. To use a changed rule, correct the orientation of the needed premises, detach in the prescribed order and correct the orientation of the result. This uses no replacement inside an implication.
* Applied to reflexive hypotheses, row 9 yields $b=P(Lb,Rb)$. Given $La=Lb$ and $Ra=Rb$ it therefore yields $a=b$, recovering the pairing rule of PRA235. Ordinary PRA proves the new rule immediately from the two fixed inverse laws of pairing.
* The shorter base $B$ enumerates the zero section with parameter precomposed by $R$. There is a subtlety. One must **not** first assume a right identity for arbitrary raw terms. Put $D=P(L,R)$ and $B_*=P(Z,D)$. Associativity and the two projections give $L(Da)=La$ and $R(Da)=Ra$, hence $Da=a$ by pairing extensionality. Distribution $P(a,b)c=P(ac,bc)$ follows by applying both projections. Call $a$ normalized if one has proved $aD=a$. The terms $D,L,R,Z,SD$ are normalized, and normalized inputs are closed under pairing and composition by distribution and associativity. In particular $B_*,B,U$ are normalized. For $j=J(a,b)$, we have $(jD)B=jB=aR$ and $(jD)U=jU=j(UD)=(bj)D=b(jD)$. Row 10 therefore proves $jD=j$ as well.
* Translate the old arrow calculus by replacing its successor with $SD$ and keeping the other atoms and operations. Every translated term now comes with a proof of normalization. Its advance is unchanged since $(SD)L=SL$. We have $B=B_*R$ and $B B_*=B_*$ by distribution. Right-compose row 4 by $B_*$ to get $J(a,b)B_*=aD=a$ for translated $a$. An old uniqueness premise $aB_*=b$ gives $aB=bR$ by right composition with $R$. These fixed templates implement every use of the old two iteration rules and uniqueness. Conversely in the ordinary interpretation row 4 follows by precomposition, and the new row 10 by right composition with $B_*$ followed by ordinary iteration uniqueness. This is a syntactic translation in PRA and needs no stronger metatheory.
* The ordinary compiler of PRA235 takes an unrestricted PRA refutation to a ground proof of $0=1$ and then to Horn equation proofs including $Z=(SD)Z=SZ$. All rule applications there use equation premises, so the preceding replacements apply line by line. In the new codes $ZB=Z$ and $ZU=Z=SZ$, with $ZR=Z$, while $LB=Z$ and $LU=SL$. Uniqueness therefore equates $L$ and $Z$ via $J(Z,S)$. Right composition with $P(S,Z)$ gives $S=Z$, hence $L=S$.
* Conversely, decode raw arguments by descent on their codes. Instantiate the same pointwise ordinary equation proofs as in PRA235, using the new pairing rule and the indicated order and orientation. In particular iteration uniqueness is quantifier-free induction with parameters. All genuine formulas have a spine of zero or more equality antecedents ending in an equality. Equations have residue 2 and implications residue 0. Detachment thus removes the leading antecedent of a proved implication, using exactly a proof of that equation. A proof of $F$ gives an ordinary contradiction by applying the resulting projection-successor equality at zero.

## The literal and its register actions

Run `python -B verify.py` with assertions enabled and Python 3.10 or later. This checks an explicit map from [sparse labels](sparse.tm) to the dense table, respecting both bit actions of every state and the separate terminal. In sparse labels move 11,832 enters 57 with head at $-8$. In the 48-cell window at offsets $-39$ through $8$, all cells $-39$ through $-1$ and $2$ through $7$ are marked, and all others are clear. Going left from $-40$ one sees 19 ones, two zeros, then blocks $W,Y,T,L,A,D,H,X$ consisting of $v+1$ ones and a zero for each value $v$. Initially $W=9,T=3$ and the others are zero. All farther cells are zero.

The [verifier](verify.py) compares the complete startup tape. It explores all 2,292 instruction and window pairs starting from program site 21. There are 1,291 increments, 1,000 decrement tests, one halting site and 3,291 returning legs. It checks both outcomes of every test. Across all outward and return legs it replays 356,669 moves with maximum 123 per leg. An outward path may return to the window root. An inward path ends on the first return to it. Fourteen mutated controllers or files and one wrong register graph are negative controls.

For unbounded files use the unary-file induction at the end of [the PA engine proof](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/DIRECT.md). The exact checked sparse rows are unchanged. Increment selector $9+j$ and decrement selector $18+j$ address block $j$ counting from zero. The selectors skip separators, a successful carry shifts the gate and grows the padding, and a failed decrement preserves the file and padding. Success returns in 26 and failure in 27 across any padding. Thus each register step has positive cost linear or less in the current occupied span including gaps and increases that span by at most two. A supplied literal halting history can be parsed using at most its length plus one steps, as determinism forbids a continuing segment from passing a terminal move.

Here are the relevant arithmetic actions of the register program. The reader increments $K(X,Y)$ by one per unit, then transfers $Y$ to the drained source. The pair loop with $T=t,X=x$ adds $K(t,x)$ to its output and clears both inputs. Indeed when $x>0$ it increases $t$ and decreases $x$ by one, spending one unit of the old code. When $x=0$, transferring $t+1$ and decrementing leaves $t$ to begin the next diagonal, and the loop stops at the empty diagonal. Thus a push sets $W=K(T,W)$ and $T=0$. The cons operation reads a saved operand and applies the pair loop followed by a triple increment per unit plus one more triple. Its result is $I(\text{saved},T)$. In the word, P pushes, A, D and H push then copy the indicated register, C is cons, and i increments $T$. The verifier independently reconstructs the eleven formula trees and $V$ from the word. R adds $D$ to $H$ clearing $D$, the two X operations read fields into $D$ additively, G transfers $A$ to $Y,X$, and the final F compares $H$ and $X$ destructively. The shift comparison instead adds one to an empty $X$ and compares with the sum of top and cache.

## Commands and soundness

Write $s(v)=K(0,v)$. At a command boundary with $W>0$ the effective cursor is $s(Y)+L$ and $X=A=0$. In this section $L,H$ denote registers when used in register lists. Each digit read takes $f$ and continues on $g$. The initial digit is a tag.

* Shift has tag zero. It detects $T+H=1$ and otherwise moves $H$ to $T$ and pops $W$ into $H$.
* MP$(z)$ has digits $1,z$. It adds $z$ to $D$, tests $H=I(T,D)$, and clears $H$. Equality pushes zero and sets $T=D$. Failure sets $T=0$ without a push.
* AX$(c,x,y)$ has digits $c+2,y,x$. From $T=t,H=v,D=u$, use the parameters $A=c,H=h=v+u,D=d=y+x$. The word saves the old $t$ followed by all eleven rows in the prescribed order, sets $T=V$, clears $H$ and leaves $Y=c,D=d$. If $h=c$, read one compulsory MP field on the new cursor $s(c)+r$ where $r$ is the raw remainder. This necessarily misses against $H=0$, so adds the field to $d$ and clears $T$.

These effects follow from the checked register program including the tests that drain both operands on mismatch. The first two shifts have test sums 3 and 0 and leave $W=0,H=2$. At $W=0$ with $H=e,L=m$ the renewal loop clears the top and drains $H$, setting $T=e+1,A=e$ and cursor $e+m$. Thus the first command is forced AX with $c=e+f(e+m)-2$. Its first save is the positive protected bottom $e+1$. A stack over a positive bottom stays positive. The only operation exposing this bottom is a continuing shift and renewal intervenes before any use of it, increasing $e$ by one.

Above the protected bottom annotate values by neutral 0, bridge $V$, or an actual proof of a formula spine. The same holds for active $T,H$ between ordinary commands. The neutral value cannot match the positive implication constructor. A hit on a genuine major requires a genuine equation minor by residue and injectivity, since $V$ also has residue 0. Record a detachment. A hit on $V$ first requires $T=F,D=1$, giving a prior proof of $F$. Until then no active value is 1. A detecting shift therefore also entails an earlier proof of $F$. This works across arbitrary failed commands, zero fields and renewals.

## Compiling an arbitrary proof

Write $A_0$ for AX$(0,0,0)$ and $Z_0$ for AX$(0,0,1)$. Include an extra digit zero precisely at a planned collision. Define

$$
 \mathcal P=A_0\,\mathrm{Shift}^{11}\,\mathrm{MP}(0),
 \qquad
 \mathcal R=\mathcal P\,\mathrm{Shift}^2.
$$

After eleven shifts $T$ is the second emitted theorem and $H$ the first. Since no emitted row is an implication with consequent zero and $D=0$, MP misses. Thus $\mathcal P$ saves the old top and clears $T,H,D$. The word $\mathcal R$ restores the old top and pops one prior item into $H$ while clearing $D$. Any earlier detection suffices.

Starting with $T=H=D=0$ over a protected tail, compile a proof to its conclusion in $T$, restoring this tail with $H=D=0$.

1. For a leaf use $\mathcal P$, MP$(h)$ and AX$(c,d,0)$. Number the eleven stored theorems from newest to oldest as $1,\ldots,11$. Select $j$ by $\mathrm{Shift}^{j+1}\mathcal R^{12-j}$. There are thirteen new saves including the initial zero, so the final pop exposes that zero and the tail is restored.
2. To obtain $V$ use $\mathcal P$, MP$(1)$, AX$(0,0,0)$ and $\mathcal R^{13}$. This AX avoids collision.
3. For detachment compile $I(a,b)$, apply $\mathcal P$, compile $a$, then apply $\mathcal R$, MP$(b)$ and $\mathcal R$. The hit supplies the zero popped by the last $\mathcal R$.

Use the bridge as final major with a proof of $F$, and append a shift to detect 1 if not already detected. All collision decisions can be computed forward. Encode the resulting body backwards from a terminal cursor at least the maximum of 20, the command count plus two and $s(C+1)$ for its largest $c=C$. For desired next cursor $v$ take $s(v)$ for Shift, $K(1,K(z,v))$ for MP and $K(c+2,K(y,K(x,r)))$ for AX. Set $r=v-s(c)$ normally and $r=s(v)-s(c)$ on a compulsory zero. Each positive ordinary cursor decreases strictly since $K(c+2,b)>s(c)+b$ and $g(v)<v$ for $v>0$. At zero only shifts remain. Denote the encoded body by $w$.

Prepend MP$(1)$ MP$(1)$ $Z_0^{2w-3}$ $A_0$ MP$(0)$. The first MP makes $D$ positive and clears $H$. The second misses. Each $Z_0$ avoids collision and leaves $D=1,H=0$, then $A_0$ clears $D$ without collision and the last miss clears $T$. This prefix has exactly $6w$ digits, all at most two, and provides more than enough saves to protect the body. Denote the full cursor by $u$ and set $u_i=g^i(u)$. Thus $u_{6w}=w$.

## The cursor is actually reached

The following adapts the PA engine renewal estimate, using the twelve saves per AX to simplify its middle range. Set

$$
 a=s(u)+2,\quad b=K(a,0),\quad N=s(b),\quad E_0=N-10u,\quad M(v)=\max\{j:s(j)\le v\}.
$$

We have $g(v)\le M(v)\le\lfloor v/2\rfloor$. If $e+m\le N$, then the first effective cursor after the forced command is at most $s(2N)$ because $c\le2N-2$ and $r\le N$. If $t$ further AX commands occur, exposure requires at least $12+12t$ shifts. All other commands decrease positive cursors. Thus the next residual satisfies

$$
 m'\le M^{12+12t}(s(2N))\le M^{8+12t}(2u+2)
$$

by $2N\le s^3(2u+2)$. Powers on functions mean iteration. Starting at $e=2,m=0$, this gives arrival at $E_0$ with $m\le 2u+2$ unless detection occurred earlier.

Near the target set $k=N-e-m$ with $1\le k\le10u$. The identities $N-k=K(k,b-k)$ and $b-k=K(k-1,a-k)$ give forced $c_0=N-m-2$, fields $y=k-1,x=f(a-k)$ and raw remainder $r_0=g(a-k)$. Hence $d=x+y\le11u$ and $r_0\le u$. After a forced miss a positive remainder $r$ produces another AX by

$$
 s(c)+r=K(c+2-r,r-1).
$$

Its new parameter is $c-r$, fields sum to at most $r-1$ and raw remainder becomes $g^2(r-1)$. The total parameter drop is below $2u$, leaving every parameter above $11u$. Incoming $H$ is zero along this chain, hence none collide. At zero remainder one shift gives a bare cursor at most $N$.

From a bare cursor at most $N$ the sum of MP increments before another AX is at most $b$ by $g(v)\le b$ and $f(v)+g(v)\le v$. For any subsequent AX, consider the last one. Its fields sum to at most $b$. A compulsory field plus later MP increments also cost at most $b$, since $f(v)+g(v)\le b$ when $v\le N=s(b)$. Thus $D\le 2b$ at exposure. For a forced collision at $E_0$ with zero remainder the compulsory field is zero and the same bound holds. For a positive remainder the extra field is $c_0+2-r_0$, giving $D=N+k-1+x-m-r_0>N$ because $k=10u-m$ and $m\le2u+2$ there. This stays above $N$ until another AX, when the last-AX estimate applies. Consequently at each next renewal $D\le2b$ or $D>N$, excluding equality with $c_0$. This justifies the forced-miss induction beyond $E_0$.

For $k\ge2$ we need $m'\le\max(0,k-3)$. For $k\ge u+2$ this follows directly from $m'\le\lfloor(2u+2)/256\rfloor$. For $2\le k\le u+1$ set $p=k-2$ and choose the first positive $t\le3w$ with $u_{2t}\le p+t$. Such $t$ exists as $u_{6w}=w$. The successive raw remainders for $i<t$ are $u_{2i}-p-i>0$. Indeed $a-k=s(u)-p$ gives the initial one. For $i+1<t$ apply $K(q,v)-j=K(q+j,v-j)$ twice with $j=p+i+1$, permitted because $u_{2i+1}\ge u_{2i+2}>j$. Thus at least $t$ further AX commands occur. The bounded digits give $M(2u_i+2)\le 2u_{i+1}+2$ for $i<6w$ by $2K(2,v)+2<s(2v+3)$. Hence

$$
 m'\le M^{8+12t}(2u+2)
 \le\left\lfloor\frac{2p+2t+2}{2^{8+10t}}\right\rfloor.
$$

This is below $p$ for positive $p$ and zero otherwise. Each renewal therefore preserves $e+m\le N-2$ or reaches $e=N-1,m=0$.

There the forced miss has $c=N-2,y=0,x=u+1,r=0$. A shift leaves $D=u+1$ and cursor $N-2=K(2,K(1,K(0,u)))$. This forces $Z_0$ without collision and launches the padded prefix on cursor $u$.

All constructions are primitive recursive on the supplied witnesses. Through detection there are at most $2+13N(1+s(2N))$ commands counting compulsory fields inside AX. Indeed positive cursors strictly decrease after each forced launch and once zero is reached the remaining shifts consume at most the number of earlier saves, bounded by twelve times the number of AX commands plus the number of MP commands. More directly there are at most $1+s(2N)$ positive-command slots including the forced command per renewal and at most $12(1+s(2N))$ remaining zero shifts. Iterate the register and window costs on the evolving records. Bounded induction on the witness codes and the fixed syntax and graph templates therefore suffices in PRA.

## External elementary proof printer

For the outer EFA proof use [the elementary printer](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/efa-row-bounds-20261129/PRA241-and-NBG192.md). A literal halting history of length $t$ gives unary values bounded by the visited interval at every frame. Its command annotations need at most a constant times $t+1$ proof pointers and saved items. Even if a proof list is fully expanded, the resulting binary tree is at most exponential in this length. Every observed raw term and subterm has code bounded by the observed value. Term trees descend strictly and have branching at most two, so their written expressions and the corresponding defining graphs have elementary bounds. The pointwise proofs instantiate fixed templates, including the pairing reconstruction and final calculation at zero. No variable-rank elimination enters this direction. Thus EFA converts a halt into an ordinary PRA refutation.

For the other three theories translate that refutation using the elementary graph and induction printer in the same note. In the opposite direction insert the fixed PRA implication $\neg H_*\to\mathrm{Con}(\mathrm{PRA})$ into the object theory and apply [Sieg's reduction as stated by Simpson, §4](https://sgslogic.net/t20/papers/hilbert/node4.html) to a proof of contradiction. It gives $\mathrm{Con}(\mathrm{PRA})\to\mathrm{Con}(\mathrm{WKL}_0)$ internally, and hence the corresponding implication to consistency of the two included theories. Variable-length use of this conservation result is confined to the object theory.

Under $\mathrm{Con}(T)$ the first printer rules out a genuine halt. From any proposed $T$-proof of a numerical upper bound at 175, EFA can print the verified continuing prefix through that numeral, combine it with the alleged bound inside $T$, and insert the fixed implication to obtain a proof of $\mathrm{Con}(T)$ in $T$. The [formalized second incompleteness step](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/NUMERICAL-DETERMINATION.md) contradicts the assumption. The argument rules out numeral values and does not require arithmetical soundness.

## Credits and scope

The register implementation, file checks and scheduler argument modify the joint construction documented in [PA141](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/REVIEW.md). Credit the PRA235 and PA141 authors, James Chang for the register protocol, and H. Hernan Moraldo and Google DeepMind’s Cryptids project for contextual control and formal templates. The emitter, proof compilation, control graph, state sharing, state numbering, word checker and enumeration estimates here are modified. The [MIT](LICENSE-Chang) and [Apache](LICENSE-Apache) notices apply to the respective covered antecedents. AI-assisted research and drafting. No upstream endorsement, independent human review, proof-assistant certification or optimality claim.
