# A ternary recursion for the uniform relative Ackermann hierarchy

Working proof, 20 December 2026. This is an arithmetic supplement to [AckermannClosure](../AckermannClosure.tex). No machine semantics or state count is assumed here.

## 1. Systems and claims

Write $G_n(a,b)=G(n,a,b)$. Let $P_G$ be PRA with all primitive recursive descriptions relative to the ternary $G$, quantifier-free induction with parameters in this whole language, and the universal equations

$$
G_0(a,b)=a+b,\qquad
G_n(a,b)=G_{n-1}\bigl(b,2+G_n(a-1,G_n(a,b-1))\bigr)
\quad(n,a,b>0).
$$

For positive $n$ the axes are free. Let $H$ satisfy the same two equations with both positive-stage axes zero. The symbol $P_H$ denotes the corresponding stronger presentation. The canonical ordinary graph uses finite traces with listed inputs, output, and earlier child references. At stage zero use addition. On a positive-stage axis use zero. At a positive interior cell use the three children, in order,

$$
(n,a,b-1)\mapsto t,\quad (n,a-1,t)\mapsto u,\quad
(n-1,b,u+2)\mapsto v.
$$

The output is $v$. Even on the first row the trace may require all three children. Sharing earlier computations is allowed. Let $T_H=I\Sigma_1+\mathrm{Tot}(H)$, with one assertion of existence of a finite computation for **all three** arguments.

The comparison hierarchy has $F_0(x)=x+2$, zero axes for every $D_k$, and

$$
D_k(a,b)=F_k\bigl(\max(t,D_k(a-1,t))\bigr),\qquad
t=D_k(a,b-1),\qquad F_{k+1}(x)=D_k(x+1,x+1).
$$

Here $a,b>0$ in the first equation. Use the finite traces in AckermannClosure, including the diagonal call at the preceding stage when $k>0$. Distinguish

$$
T_{\rm fin}=I\Sigma_1+\{\mathrm{Tot}(D_{\bar k}): k\in\mathbb N\},
\qquad
T_{\rm all}=I\Sigma_1+\forall k\,\mathrm{Tot}(D_k).
$$

In the first theory each numeral has its own axiom. In the second there is one uniform axiom.

The conclusions are as follows.

* A primitive recursive description relative to $G$ recovers the canonical $H$, with its equations provable in $P_G$. Therefore EFA proves $\mathrm{Con}(P_G)\leftrightarrow\mathrm{Con}(P_H)$ for ordinary proofs with unrestricted cuts.
* EFA proves the equivalence of the two uniform trace totality statements for $H$ and $D$. The comparison has fixed linear changes of arguments. For $L(x)=2x+2$,

$$
L(D_k(a,b))\ \le\ H_{k+1}(a+1,L(b)),\qquad
L(H_{k+1}(a,b))\ \le\ D_k(L(a),L(b)).
$$

* EFA proves $\mathrm{Con}(T_H)\to\mathrm{Con}(P_G)$, and ordinary PRA verifies the converse using the relative existential-induction reduction. This suffices for the ordinary numerical Busy Beaver inference. No claim of an EFA verification of that last reduction is needed.
* Both $P_G$ and $T_H$ prove $\mathrm{Con}(T_{\rm fin})$, using the previous finite-stage calibration. Thus, if consistent, $T_{\rm fin}$ does not prove the uniform totality assertion. On the other side $I\Sigma_2$ proves $\mathrm{Con}(T_H)$.

## 2. Finite caps

For $K\ge2$ use $[x]=\min(K,x)$, and scan the stages up to a supplied stage $N$. At each stage scan all $0\le a,b\le K$ by row and then column. Write $h_n$ and $d_k$ for capped entries. Whenever a larger input is displayed in a capped expression it is first clipped to $K$. In particular

$$
h_0(a,b)=[a+b],\qquad
h_n(a,b)=h_{n-1}\bigl(b,[2+h_n(a-1,h_n(a,b-1))]\bigr)
$$

at interior cells, with zero positive-stage axes. One may compute the first positive row or column directly as $h_{n-1}(b,2)$. This shortcut follows from the zero axes. For $d$ use $f_0(x)=[x+2]$ and $f_{k+1}(x)=d_k([x+1],[x+1])$. The recursion for $d$ then uses the same maximum as for $D$.

These are elementary finite tables. For example $(N+1)(K+1)^2$ blocks of $K+1$ bits per table suffice for entries. All assertions about rows, pairs of rows, and comparisons of tables can be checked by bounded scans. Sections 2 and 4 therefore use bounded induction in EFA, including for nonstandard supplied caps and stage counts.

### Lower bounds and monotonicity

For $n,a,b>0$,

$$
h_n(a,b)\ge[b+2],\qquad
b\ge2\ \Longrightarrow\ h_n(a,b)\ge[a+b].
$$

For $a,b\ge2$ put $t=h_n(a,b-1)$ and $u=h_n(a-1,t)$. Then

$$
 h_n(a,b)\ge [u+b+2]\ge[t+b+4].
 \tag{1}
$$

Indeed, the preceding stage at arguments $b,z$ with $z\ge2$ gives at least $[b+z]$, by addition at stage zero or the second bound at a positive stage. This gives the first bound everywhere in the interior and the second for $a=1$. Otherwise $t\ge[b+1]\ge2$, so $u\ge[a-1+t]$ and $u\ge[t+2]$. These inequalities prove the remaining assertions by the table order.

Each $h_n$ is nondecreasing in both coordinates. The base is addition. First compare consecutive rows using the previous stage's monotonicity and the just established bounds. At $b=1$ all positive rows agree. At $a,b\ge2$, $h_n(a,b-1)\ge b$, so (1) gives $h_n(a,b)\ge h_n(a-1,b)$ using column monotonicity in the preceding row. For that column monotonicity, the first positive row is $h_{n-1}(b,2)$, and subsequent rows use (1). Equivalently complete each row's column comparison before its comparison to the preceding row.

In particular, for $n\ge1$ and $3\le q\le K$,

$$
 h_n(q,2)\ge h_n(q-1,3)\ge h_n(q-2,q+1).
 \tag{2}
$$

The first step uses $h_n(q,1)\ge3$. The second uses $h_n(q-1,2)\ge[q+1]$. The column argument on the right is clipped.

For $d$, induction on the stage gives nondecreasing $f_k$ with $f_k(x)\ge[x+2]$. Thus every positive row increases by at least two up to saturation, giving $d_k(a,b)\ge[2b]$ for $a>0$. At $b=1$ all positive rows have value two. For $i\ge1,p\ge2$,

$$
 d_k(i+1,p)\ge[d_k(i,p)+2p-2].
 \tag{3}
$$

In fact $d_k(i+1,p-1)\ge[2(p-1)]$, and the next step applies $f_k$ to at least $d_k(i,[2(p-1)])$. If $2(p-1)\ge K$ the latter is saturated. Otherwise the row increments give (3). This proves row monotonicity and $d_k(a,b)\ge[2a+2]$ for $a\ge1,b\ge2$, starting with $d_k(1,2)\ge[4]$. The diagonal defining $f_{k+1}$ now gives its monotonicity and growth. Also $f_{k+1}(x)\ge f_k(x)$, since $d_k(x+1,x+1)\ge d_k(1,x+1)\ge f_k(x)$ with inputs clipped. The table order then gives $d_{k+1}(a,b)\ge d_k(a,b)$.

### Projection and traces

For two caps $K\le M$, entries on the smaller rectangle at cap $K$ are the clips of the corresponding entries at cap $M$. For $h$, compare in scan order. The first row and column reduce to the preceding stage. Else if the first supplied child at cap $M$ reaches $K$, the second reaches $K$ by its positive row bound and the parent reaches $K$ by the preceding stage bound. If only $u+2$ reaches $K$, that last argument still forces saturation. When neither reaches $K$ use the earlier comparisons directly. For $d$, a clipped first child is already in the maximum. A clipped second child or a diagonal argument reaching $K$ also forces saturation. The starting rows, axes and addition are immediate.

A target has a trace iff it is strictly below the cap at some cap covering its arguments. In one direction take a cap greater than all fields of the supplied trace plus two and compare nodes in order. In the other direction list all unsaturated cells in the rectangle with references. At $h_n(a,b)<K$ the preceding column is unsaturated by monotonicity, even at $a=1$. The second child and $u+2$ are below $K$ by the lower bound on the preceding stage. This supplies the third child with its exact argument. The argument also handles $b=1$. At $d_k(a,b)<K$ both children and the successor of their maximum are below $K$. This constructs full traces, with no reliance on omitting unused calls. Projection proves uniqueness and agreement between any two sufficient caps.


## 3. Removing the free axes inside PRA

The key device is a descent test for a single bad tuple. Suppose a quantifier-free badness test with extra state data has a primitive recursive successor relative to $G$ sending every bad state to a bad state with strictly smaller lexicographic triple $(n,a,b)$. Then no state is bad, provably in $P_G$. From a given starting state perform $b+1$ steps. If badness persists then the pair $(n,a)$ has decreased, since otherwise $b$ strictly decreases throughout. Apply that whole block $a+1$ times, recomputing each inner bound from its new starting state. The first coordinate must decrease. Apply these two-level blocks $n+1$ times. The contradiction uses only inductions on finite histories with beginning and ending coordinates as parameters. Each iteration is primitive recursive relative to $G$. There is no induction on an unbounded statement of row totality or on a universally quantified comparison over the other arguments.

For example this proves $G_n(a,b)\ge b+2$ at all positive triples, and $G_n(a,b)\ge a+b$ also when $b\ge2$. If either inequality fails, first test the required lower bound at $(n-1,b,u+2)$ as in Section 2, treating stage zero by addition. If $a,b\ge2$ test the first bound at $(n,a,b-1)$ and then the second at $(n,a-1,t)$. A violation of one tested bound gives the next bad triple. Otherwise the arithmetic proving (1) without clipping applies, a contradiction. When $a=1$ or $b=1$ only the preceding stage bound is needed. This argument makes no claim of monotonicity for $G$.

In fact normalization does not need these bounds on $G$. Fix $K\ge2$. We claim

$$
 h_n(x,y)\le G_n(a,b)\quad
 (0\le x\le\min(a,K),\ 0\le y\le\min(b,K)).
 \tag{4}
$$

Use the extra state $(x,y,K)$ in the descent test. A violation is impossible at stage zero or on a small-table axis. At a positive violation set $t=G_n(a,b-1)$ and $u=G_n(a-1,t)$. When $x=1$ or $y=1$, descend to the comparison at $(n-1,b,u+2)$ with small coordinates $(y,2)$, by the shortcut. Otherwise set $t'=h_n(x,y-1)$ and $u'=h_n(x-1,t')$.

1. If $t'>t$, descend to $(n,a,b-1)$ with $(x,y-1)$.
2. If $t'\le t$ but $u'>u$, descend to $(n,a-1,t)$ with $(x-1,t')$.
3. In the remaining case descend to $(n-1,b,u+2)$ with $(y,[u'+2])$.

Each step preserves the coordinate restrictions and strict failure of (4). The three loops exclude every violation.

Now take

$$
 K=\max(2,a,b,G_n(a,b)+1)
$$

and return $h_n(a,b)$ at this cap. This is a fixed primitive recursive description relative to $G$. It is unsaturated by (4). At any larger cap it has the same value, by projection. Consequently it obeys all the canonical equations. For a positive cell compare its three child computations with their own caps to the entries at the parent cap, where all three are unsaturated. A common larger cap gives equality. This is a proof in $P_G$ using just bounded table calculations and the descent lemma.

The reverse interpretation sets $G=H$. In the forward interpretation replace the $H$ leaf in every relative primitive recursive descriptor by the just constructed $P_G$ description. The recursion equations and the quantifier-free induction schemes are preserved, and fixed proofs replace the extra equations. These are elementary transformations of ordinary proofs with cuts, verified on the written descriptions in EFA. In particular the free axes cannot lower the consistency strength. They can make individual values arbitrarily large.

## 4. Uniform comparison

Fix $K\ge2$ and use the clipping convention of Section 2. The stronger finite assertions are

$$
 [L(d_k(a,b))]\le h_{k+1}(a+1,L(b)),\qquad
 [L(h_{k+1}(a,b))]\le d_k(L(a),L(b)).
 \tag{5}
$$

We prove both by bounded induction in stage, row, column order. In each proof we may assume the right side is unsaturated as the other case is automatic. Write $n=k+1$.

### From $d$ to $h$

At $a=0$ or $b=0$ the left side is $[2]$ and the right side supplies at least that. In the interior, unsaturation implies $a+1<K$ and $L(b)<K$ by the positive row and column bounds. Write

$$
 t=d_k(a,b-1),\quad v=\max(t,d_k(a-1,t)),\quad
 p=h_n(a+1,L(b-1)),\quad q=h_n(a+1,L(b-1)+1).
$$

Both $p,q$ are unsaturated. The previous column comparison gives $p\ge L(t)$. The previous row comparison and monotonicity give

$$
 h_n(a,p)\ge [L(d_k(a-1,t))].
$$

Also $h_n(a,p)\ge[p+2]$. By (1), since the middle column is at least three,

$$
 q\ge h_n(a,p)+5\ge L(v)+5.
$$

There is no hidden loss to clipping since $q<K$. The second new column gives

$$
 h_n(a+1,L(b))\ge h_n(a,q)\ge h_n(1,q)=h_k(q,2).
$$

For $k=0$, $h_0(q,2)=[q+2]\ge[L(v+2)]$, as required for $F_0(v)=v+2$. For $k>0$, use (2) and the previous stage comparison to get

$$
 h_k(q,2)\ge h_k(q-2,q+1)
 \ge h_k(v+2,L(v+1))
 \ge [L(d_{k-1}(v+1,v+1))].
$$

Here $v+1<K$ by the slack in $q$. This proves the first half of (5).

### From $h$ to $d$

At $a=0$ or $b=0$ the claim follows from the positive row bound for $d$. In the interior $L(a),L(b)<K$ by the column and row bounds for $d$. Set

$$
 t=h_n(a,b-1),\quad u=h_n(a-1,t),\quad
 p=d_k(L(a),L(b)-1),\quad v=d_k(L(a)-1,p).
$$

Since $L(a)\ge4$, $v\ge p$ and the final cell is $f_k(v)$. Both $p,v$ are unsaturated. By the preceding column comparison and monotonicity $p\ge L(t)$, and by growth $p\ge 2(L(b)-1)=4b+2$. Apply (3) at $i=L(a-1)=L(a)-2$ and then the preceding row comparison. Unsaturation removes clipping and gives

$$
 v\ge d_k(L(a-1),p)+2p-2\ge L(u)+2p-2.
$$

Thus $v+1\ge L(b),L(u+2)$ and $v+1<K$. For $k>0$ the previous stage comparison gives

$$
 f_k(v)=d_{k-1}(v+1,v+1)\ge
 d_{k-1}(L(b),L(u+2))
 \ge [L(h_k(b,u+2))].
$$

When $k=0$, $v+2\ge L(b+u+2)$ follows from $p\ge4b+2$. This gives the same conclusion by addition, proving the second half.

To pass from (5) to totality, ask for a trace at the inputs on the right and increase the cap to cover the requested coordinates and offsets. Projection keeps the right side unsaturated. The left entry is therefore unsaturated and supplies a trace by Section 2. The stage-zero $H$ is just addition. Every step of this implication is elementary on the supplied data. It proves the equivalence of the two uniform trace axioms over EFA. The same argument recovers uniform $D$ inside $P_G$ by a fixed relative primitive recursive table, choosing a cap strictly above the majorant on the right.


## 5. Ordinary proof transfer

Use explicit primitive recursive descriptor trees, arithmetic proof strings with earlier-line references, and elementary encodings of finite traces. The four relevant steps have different metatheories.

1. **Interpreting the oracle theory in ordinary arithmetic.** In $T_H$ the canonical trace is a total $\Sigma_1$ graph. Compare matching inputs in two completed traces by bounded induction on the sum of the two node indices. The first children agree, so the second inputs agree, and their equality supplies the same preceding-stage arguments. Thus the result is unique. Concatenating traces and appending a node proves the recursion equations. Each primitive recursion relative to $H$ has a $\Sigma_1$ computation graph by recording a finite history with the component traces. Existence of a correct prefix is a $\Sigma_1$ induction. A quantifier-free formula with relative symbols becomes the existence of a list of computed terms giving its truth bit one. The resulting induction is available in $T_H$. This converts a $P_H$ refutation into a $T_H$ refutation. It uses the same elementary syntax templates as the first half of AckermannClosure, section on ordinary arithmetic, with one ternary oracle. In particular the proof printer never evaluates $H$. On a descriptor tree of size $s$ each node copies earlier graph proofs and strings at most polynomially in $s$ many times with variables for arguments. The resulting fixed number of graph expansions and proof traversals has elementary bounds. Thus EFA proves $\mathrm{Con}(T_H)\to\mathrm{Con}(P_G)$.
2. **Supplying ordinary traces inside the oracle theory.** Sections 2 and 3 already give $P_H$ a relative primitive recursive trace witness at every triple, taking $G=H$. If equality to the named oracle is wanted, compare the recovered function with $H$ by the same lexicographic descent. At unequal outputs one of the first children differs, or the first children agree and the next ones differ, or both agree and the preceding-stage children differ. The axes and stage zero agree. Hence they are identical without an extra induction scheme.
3. **Eliminating existential induction.** In $P_H^+$ add induction on one existential block over a quantifier-free matrix. This interprets $T_H$ by the preceding step and the usual primitive recursive tests for bounded formulas. Use [RelativeHerbrand in the LT164 evidence archive](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164-evidence.zip), sections 2–4, to convert a $P_H^+$ refutation to one of $P_H$. Retain the finitely many universal equations for $H$ as ordinary universal hypotheses in the extraction. All new descriptions for deleting a last challenge are primitive recursive relative to $H$. The construction works for a ternary function just as for a unary function, or one may pack its three arguments into one using ordinary primitive recursive pairing. This reduction is primitive recursive with correctness verified in ordinary PRA. Consequently PRA proves $\mathrm{Con}(P_G)\to\mathrm{Con}(T_H)$. The first-order presentation of PRA used for this outside inference embeds in $I\Sigma_1$ by the usual computation graphs. It does not require adding any induction with an unbounded oracle quantifier to the object theory $P_G$.
4. **Conditional numerical application.** Suppose a machine construction establishes in EFA the equivalence of its divergence with $\mathrm{Con}(P_G)$. Then EFA proves $\mathrm{Con}(T_H)\to\mathrm{Div}$, and $T_H$ proves $\mathrm{Div}\to\mathrm{Con}(T_H)$. These two implications suffice for the padded Busy Beaver argument. In EFA with $\mathrm{Con}(T_H)$ a proposed $T_H$ proof of a numerical upper bound can be combined with a verified survival prefix and the fixed internal implication to produce a $T_H$ proof of its own consistency, contradicting formalized second incompleteness. Only the additional exclusion of a proof of halting uses arithmetic $1$-consistency. No specific machine equivalence is claimed in this note.

## 6. Separation from the finite scheme

Let $B$ be the function theory of AckermannClosure with one symbol $D_{\bar j}$ for each numeral stage, relative primitive recursion, and quantifier-free induction. Work first in $P_G$, which has the **uniform** table function $D(k,a,b)$ by Sections 3 and 4. Let $m$ be the greatest stage index appearing in any descriptor, formula, or instance certificate of a supplied finite ground list for $B^\forall$. Take $m=0$ if no stage appears. Set

$$
 R_i(n)=D_{m+1}(i+1,n).
$$

All oracle leaves on arguments at most $x$ satisfy

$$
 D_j(a,b)\le D_m(x+1,x+1)=F_{m+1}(x)
 \le R_0(x+1)\qquad(j\le m).
$$

The first inequality uses the capped stage and coordinate comparisons, with a common sufficiently large cap. The last uses $R_0(x+1)=F_{m+1}(R_0(x))$ and $R_0(x)\ge2x$. In particular the base driver here is $F_{m+1}$, with the unshifted positive row indexed by $i+1$.

Apply the uniform evaluation construction in AckermannClosure, section on growth bounds, with these finitely many oracle leaves. Its only dependence on the original free oracle in the growth argument is the displayed base bound. For a descriptor $e$ on a tuple of maximum $x$ the bound is $R_{2|e|}(x+8)$. To recall the composition and recursion checks, put $N=x+8$. Then

$$
 R_{r+1}(N-1)\ge R_r(2(N-2))\ge R_r(N)+8,\qquad
 R_{r+1}(N)\ge R_r(R_r(N)+8).
$$

For a primitive recursion through $t\le x$, the successive values satisfy $y_i+8\le R_{r+1}(N+2i)$. The next call has bound at most $R_r(R_{r+1}(N+2i))$ and another column adds the slack, by at least doubling. Finally $R_{r+2}(N-1)\ge4(N-2)\ge N+2t$, so $R_{r+1}(N+2t)\le R_{r+2}(N)$. These bounds cover all recursive requests. In a table capped at the root bound keep subdescription tuples whose own bounds fit. Scan subdescriptions in postorder and use the retained histories, with no missing call. Compare two tables on common retained inputs by bounded induction on this scan. This gives the evaluation equations for variable descriptors. All loops and bounds are primitive recursive relative to uniform $D$, including when $m$ is a variable input.

Evaluate the supplied ground terms by this evaluator. One may include ground terms as nullary composition descriptions. Compare common subterms by the same table argument. The stage equations follow from the uniform $D$ equations. The truth test for a quantifier-free matrix agrees with its indicator by induction over the finite syntax. Its last-true induction witness law follows by induction on the displayed counter, using the uniform evaluation equations at that same descriptor. All these checks are finite lists of tests relative to $D$. This proves $\mathrm{HCon}(B^\forall)$ in $P_G$.

The ground dispatcher of [Dispatcher in the LT164 evidence archive](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164-evidence.zip) gives $\mathrm{Con}(B)$ in $P_G$. Only finitely many stage symbols are numbered in any one proof. The selector construction uses primitive recursive descriptions relative to those symbols and the universal laws appearing in that proof, all available in $B$. No new stage is needed for this dispatch. The EFA equivalence $\mathrm{Con}(B)\leftrightarrow\mathrm{Con}(T_{\rm fin})$ of AckermannClosure now gives

$$
 P_G\vdash\mathrm{Con}(T_{\rm fin}),\qquad
 T_H\vdash\mathrm{Con}(T_{\rm fin}).
$$

The second assertion follows by the trace interpretation of Section 5, which preserves this ordinary arithmetic sentence. Thus if $T_{\rm fin}$ is consistent it proves neither the uniform $D$ totality axiom nor the equivalent $H$ totality axiom. If $T_H$ is consistent, EFA plus $\mathrm{Con}(T_{\rm fin})$ cannot prove $\mathrm{Con}(T_H)$, by second incompleteness inside $T_H$.

There is an explicit growth separation as well. The diagonal $h(x)=H_{x+1}(x+1,2x+2)$ dominates every unary function given by a fixed $B$ descriptor. For such a descriptor $e$ take its fixed maximum stage $m$ and put $r=2|e|+1$. For $x\ge\max(m+1,r+1,10)$,

$$
 h(x)\ge 2D_x(x,x)+2
 >D_{m+1}(r+1,x)
 \ge D_{m+1}(r,2(x-1))
 \ge D_{m+1}(r,x+8).
$$

The last expression bounds the value of $e$ at $x$. Growth of a list of descriptors alone would not establish the preceding consistency separation. That step used the uniform evaluation and proof transfers.

Finally $I\Sigma_2$ proves $\mathrm{Tot}(H)$ by $\Pi_2$ induction on the stage, $\Pi_2$ induction on the row with the preceding stage available, and $\Sigma_1$ induction on existence of computations through the current column. In the same theory $\Pi_2$ induction on the size of arbitrary primitive recursive descriptions relative to $H$, using $\Sigma_1$ induction to collect histories, gives truth of finite ground lists of $P_H^\forall$. The dispatcher gives $\mathrm{Con}(P_H)$ and the preceding transfer gives $\mathrm{Con}(T_H)$. Thus the uniform upgrade separates this theory from the finite scheme while keeping this upper bound.

## 7. Finite checks

[TriCheck.py](TriCheck.py) tests 533,792 tuples over caps 2 through 57 and eight comparison stages, including both inequalities in (5), adjacent cap projections, lower bounds, monotonicity, the first-row and first-column shortcuts, and the diagonal specialization of (4) with reproducibly sampled clipped free boundaries. It uses Python's standard library. The checks concern finite tables only. The uniform reasoning above has not been formalized in a proof assistant.
