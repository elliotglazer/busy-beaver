# Audit of the 158-state relative Ackermann construction

20 December 2026

This review concerns *A single additional row for successive relative Ackermann recursions*, source SHA-256
`53b3bb9a66c68f75a6a6867b900aa28b8479ce726c332a19edcc23010ed5192b`.
The lemma numbers refer to that version. I use $R_\omega$ for the manuscript's $R^{\rm th}_\omega$.

## Findings

| Claim | Status |
| --- | --- |
| Exact ten-row program, 158 binary working states, launch and controller closure | Reproduced with the finite checkers and a further comparison of the two assembled instruction graphs |
| $\mathsf{EFA}\vdash\neg\mathsf{Alarm}\leftrightarrow\mathrm{Con}(R_\omega)$ | Paper argument checks out, including the uniform evaluator, the two proof transformations and the passage to a union of reflection stages |
| $\mathsf{EFA}\vdash\mathsf{Halt}_{158}\leftrightarrow\mathsf{Alarm}$ | Explicit premise (C) in the manuscript. The controller specialization below supplies the paper argument using the earlier file induction and elementary simulation estimates |
| Exclusion of all numerical $R_\omega$ upper-bound proofs at $n\ge158$ under ordinary $\mathrm{Con}(R_\omega)$ | Follows in EFA using both directions of (C). No uniform reflection for $R_\omega$ is needed |
| Exclusion of proofs of halting | The soundness argument needs an additional hypothesis, for example arithmetic $\Sigma_1$ soundness of $R_\omega$ |
| Independence from $I\Sigma_2$ or from the uniform totality axiom over $I\Sigma_1$ | These theories already prove absence of the alarm and therefore, with (C), nonhalting |

I found no blocking gap in the argument with the stated proof presentation. The calculations below distinguish finite replay from proofs about arbitrary inputs. This is a mathematical audit, without proof-assistant verification.

## The theory and the proof codes

Work with the explicit finite trees, delimited strings, unary stage indices and ordinary first-order proofs with cuts of the manuscript. Put $F_0(n)=n+2$. Use zero axes and

$$
 D_k(i+1,j+1)=F_k(\max(t,D_k(i,t))),\qquad t=D_k(i+1,j),
 \qquad F_{k+1}(n)=D_k(n+1,n+1).
$$

The theory $T$ extends $I\Sigma_1$ by one finite-trace totality axiom for each numeral $k$. Write $S_m$ for the fragment with $k<m$ and $P_m$ for the single formula asserting totality at all $k<m$. Let $\rho(U)$ denote $\forall e\,(\Pr_U(\ulcorner H(\dot e)\urcorner)\to H(e))$ for the specified universal $\Sigma_1$ computation predicate. In $R_m$ the extra axioms are the first $m$ numeral instances of the fixed point $\tau(j)\leftrightarrow\rho(R_j)$. The union $R_\omega$ permits any such numeral instance. The single axiom $\forall j\,\tau(j)$ would change the result.

The intervening function theories have different jobs. $V$ closes primitive recursion under the constructor

$$
 W(0,j)=W(i,0)=0,\qquad
 W(i+1,j+1)=h(\vec u,i,j,t,W(i,t)),\qquad t=W(i+1,j).
$$

$V^+$ adds existential induction over quantifier-free matrices. $B$ uses the separately named $D_k$ and relative primitive recursion. In a universal presentation the last-true-index witness replaces quantifier-free induction. $\mathrm{HCon}$ means propositional satisfiability of every finite list of ground instances, with each identical ground equality assigned one bit.

### The equation and free axes

The raw label $J_c=E(c,0)$ at $c>0$ occupies a previously unused class. Its argument zero can serve the gate while the arguments $P(j,i)$ implement the new recursion, since the numerical interpreted pair is positive. In the forward interpretation take the step $L(P(j,v))$, retaining earlier choice parameters. The number zero used as the input of the witness does not occur in this pair range. Row 5 and the composition row both have positive left names. The diagonal at zero is handled by positive lifting as in the nine-row calculus. The preexisting equivalence certificates, bit splits and discriminator proof use a fixed label's gate uniformly over its last argument and survive the new spelling.

For the reverse construction the first positive row of $Q$ can decrease. From
$Q(i+1,j+1)=g(j,Q(i,Q(i+1,j)))$
with $g(x,y)=2+x+y+\max_{e',a,b,t,v\le x+y}h(e',a,b,t,v)$, every positive row dominates the column, and rows of index at least two increase by at least two. The majorant $M(i,j)=Q(i+1,e+i+j)$ is used only for $i>0$. At a retained $(i+1,j+1)$ let $T=M(i+1,j)$ and $Y=Q(i+1,T)$. Then $T\ge e+i+1+t$ for the preceding computed value $t$ and $Y\ge T$. For $i>0$, $M(i,t)\le Y$ by monotonicity of row $i+1$. For $i=0$ the requested child is the zero axis. Thus no monotonicity of row one is needed. The offset $e+i$ in the invariant pays for the packed parameter without any assumption about the arithmetic size of the native pair. Common retained cells in two scans have the same required children and hence agree. This makes the two axis laws and the recursion law fixed universal consequences. Their finite templates may be instantiated at each written constructor.

## Lemmas 6–10

**Uniform evaluation and its scope.** In $V(G)$ use $f(n)=n+2+\max_{i,j\le n}G(i,j)$ and the corresponding rows $R_i(n)=D(i+1,n)$. For $N=M+8$, the inequality $2(N-2)\ge N+4$ is valid even at $M=0$. The row increments of at least two therefore give

$$
 R_{r+1}(N-1)\ge R_r(N)+8,\qquad
 R_{r+1}(N)\ge R_r(R_r(N)+8).
$$

In a recursion, if $y_i+8\le Y=R_{r+1}(N+2i)$, the other arguments are also $\le Y-8$. Thus the step's cap is at most $R_r(Y)$. Two more columns cover its output plus eight. The last column requested stays within $R_{r+2}(N)$ since $n\le M$ and $4(N-2)\ge N+2n$. These estimates bound the caps of the required subcalls as well as the returned values. Consequently the table using $R_{2|d|}(M+8)$ includes every lookup made for a retained entry. Zero arity uses the single empty tuple. The postorder comparison of overlapping tables proves substitution and agreement of recursion histories through their common counter.

The evaluator is for $\mathsf{PRA}(G)$ descriptions **inside** $V(G)$. It never needs to evaluate all $V(G)$ descriptions. The witness law of Corollary 7 follows by induction on the bit of the implication with the matrix code as a parameter. This avoids a truth definition for arbitrary cut formulas.

**Selector and dispatcher.** In Lemma 8 the symbols zero and successor keep their arithmetic meanings. Translating the other applications to $G(j,L)$ therefore preserves every induction instance. The extra universal hypothesis $U$ has a quantifier-free matrix and may travel as one more root occurrence in the ordered-disjunction construction. In the last challenge group the parameters use only earlier existential variables. The winning term chosen by cases may use the last variable. The recursion on its previous answer builds the witness without referring to the recursion symbol in its own step description. Substitute the eliminating term in every earlier response as well. Earlier parameters stay unchanged. This is a primitive recursive operation on proof codes, including at an empty group. No witness is selected by evaluating the existential induction assertion.

After these deletions and a second cut removal, all remaining hypotheses are universal. If every completed matrix were true, a truth-preserving branch would end in complementary literals. The uniform evaluation laws verify all the ordinary universal matrices, leaving a false instance of $U$. Its evaluated tuple is the required counterexample. This proof takes place once in $V(G)$ and is uniform in the matrix code.

In Lemma 9 the outside EFA calculation numbers even symbols occurring only in cuts. It constructs the finite case function $g$ from the original descriptions **before** inserting it in the fixed proof. Replacing $G$ inside descriptions also commutes with the indicator and last-true-index constructors. A valuation after specialization pulls back even when terms coincide. The two contradictory evaluations of the matrix refer to the same ground term $\mathrm{Bad}_g(\bar c)$. Traversing the written matrix and applying list projections suffices. EFA neither evaluates that term nor cuts down the variable input proof. The fixed proof may use primitive recursive cut removal internally without imposing that growth rate on the external proof printer.

**Eliminating nested constructors.** In Lemma 10 the four-column estimate has enough slack. Write $w_i=m+i+8$, $A_i(j)=R_{1+i}(4(w_i+j))$. For the preceding cell of a retained successor let $T=A_{i+1}(j)$ and $Y=R_{1+i}(T)$. The invariant gives $4(w_i+t)\le T$, hence $A_i(t)\le Y$. The first of the four columns covers $Y$, so this child is retained, including the case $i=0$. With $u$ the maximum step argument one has $u,w_{i+1}\le Y/4$ and $Y\ge32$. Thus $Y\ge u+8+w_{i+1}$. The second column covers $R_1(u+8)+w_{i+1}$ and the last two double twice. This proves the invariant for the new value. At the target $4(w_a+b)\le12M+32\le32(M+1)$. All height increases belong to the syntax traversal, including those at compositions and ordinary recursions. The construction uses one extra stage above the largest child height.

For the passage to arithmetic, equal outputs for two completed traces follow by induction on the sum of node positions. Totality for a named oracle is supplied by its numeral axiom. Conversely, to print a proof of that axiom in $V^+$, scan the retained cells below the target value, supplying the zero row directly. The induction formula asserts existence of the processed trace prefix. The earlier stage theorem is used at a diagonal argument only. This suffices for the cycle

$$
 \mathrm{Con}(T)\Rightarrow\mathrm{Con}(B)
 \Leftrightarrow\mathrm{Con}(V)\Rightarrow\neg\mathsf{Alarm}
 \Rightarrow\mathrm{HCon}(V^\forall)\Rightarrow\mathrm{Con}(V^+)
 \Rightarrow\mathrm{Con}(T)
$$

in EFA.

## Lemma 16 and Theorem 17

Put $\sigma(m)=\rho(S_m)$. The two directions in Lemma 16 have different inputs.

* From $\sigma(m)$ alone one obtains $\mathrm{Tot}(D_m)$. A primitive recursive printer constructs an $S_m$ proof of the computation tag for each input $a,b$ by repeating the row step $a$ times. The earlier totality assertion, if needed, is a written axiom of $S_m$. There is no need to infer its truth outside that proof. At $m=0$ use addition of two.
* Given $P_{m+1}$, use one graph through $m$, with zero outside the range. It is total and single-valued. Induction on relative $\Pi_1$ formulas is legitimate in $I\Sigma_1$ under this hypothesis, by translating the complementary existential tests into existence of traces. For $j<m$ the oracle $D_j$ is bounded by $F_m$ at the maximum input. Thus $D_m$ supplies a uniform evaluator for the primitive recursive descriptions with indices strictly below $m$. At $m=0$ there are no such oracles. Attach $\forall w\,\neg C(\bar e,w)$ to a translated proof of $H(\bar e)$. The uniform proof transformation accepts an arbitrary finite list of universal oracle laws. All of those hold by the given traces. The false completed instance must therefore give a witness to $H(e)$. This is the needed uniform proof of $\sigma(m)$.

The fixed point in Theorem 17 avoids induction on the truth of $P_m$. For $L=\forall m\,(\tau(m)\leftrightarrow\sigma(m))$, assume only an $I\Sigma_1$ **proof code** of $L$. This code may be copied into either stage theory. In $S_m$ the $m$ numeral axioms give $P_m$ by finite cases, hence the earlier $\sigma(j)$ by Lemma 16 and the $\tau(j)$ by the copied proof. In $R_m$, derive those $\sigma(j)$ from $\tau(j)$ using the same code, then build $P_m$ by $m$ successive applications of Lemma 16 starting at $P_0$. This yields proofs of all the required numeral axioms. Both operations work when $m=0$.

The resulting primitive recursive translations give agreement of the two proof predicates on the universal computation sentences. The defining fixed point now gives $L$ inside $I\Sigma_1$ under $\Pr_{I\Sigma_1}(\ulcorner L\urcorner)$. Löb's theorem supplies a fixed proof of $L$. No inference from the truth of an arbitrary provable assertion was used. At the union level take one more than the maximum displayed extra index, or zero for none. With unary indices, copies of the two fixed proofs and the finite case derivations take elementary size. This is the EFA translation of refutations in both directions.

The quantifier over all stages in the stronger axiom cannot be introduced merely from the separate instances in $T$. It supplies the evaluator uniformly through the largest index of an arbitrary ground list. This agrees with the distinction between the union and its next reflection step.

## Discharging the controller premise (C)

Use the two-way tape, head at the origin and blank start in state zero. The machine has 316 transitions on states 0 through 157. Its only halt transition writes zero and moves left from state 44 reading zero to destination 158. The exact files are identified by SHA-256.

| File | Digest |
| --- | --- |
| machine.tm | `dda92d2ea36343af5e979bb176eb89895133e122c3391c1c354e509c006deaa6` |
| word.txt | `c853fba67d9467c12c99388484505c9171e4c2d5a474eb417e23935c0089b042` |

Run the two standalone checks with assertions enabled. Use `python -B -S check.py` inside the Jump158 directory. For the independent arithmetic test pass that directory as the argument of `python -B -S ackcheck.py`.

The following specialization uses the file induction and command semantics of the unary companion, §§2–5, and the bounds in *Elementary bounds for two binary proof-search controllers*, §§2–4. Both are in the [LT164 evidence archive](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164-evidence.zip), under `micro/challenge/qc0-164/companion.tex` and `transfer/ControllerTransfer.tex`. The finite instance and the constants which depend on the number of rows are given here.

**Finite instance.** I reran the Jump158 standalone check, the arithmetic word check and the independent launch and routing calculations. The ten expression lengths are $32,12,10,16,41,22,11,13,11,15$, totaling 183. The boundary test exercised 27,532 retained cells, including 13 positive nested requests. It witnessed decreases of the first positive row in 31 examples. The free-axis argument above supplies the general result.

Reconstruction from the NF130 table goes through 174 and 171 states to 158. After 429,138 moves the state is 98 and the head is at offset $-10$, or local cell 39 of the 50-cell window. Padding is 443. The seven registers $O,T,R,B,C,L,S$ read $0,0,9,0,30,0,49$, and $W$ is missing. The 13 local file identities and the fixed scans match those of the earlier file proof. Both window traversals close on 2,521 sites and windows with maximum span 333. They count 3,703 and 3,459 phase cases respectively. The latter covers 170,928 window and register-positivity combinations. A simultaneous traversal of the two assembled graphs gives a bijection preserving the register, arity and ordered outgoing edges. In forward and backward numbering the entries are 48 and 2472, and the first fetch tests are 16 and 2504. The other $W$ test in backward numbering is 2494.

Each extra request is a decrement of a register known to be zero and therefore returns failure without changing the file. The independent traversal begins with virtual $W=1$ and allows for the accompanying stack debit on the first test. Closure then gives the required induction on phases using the earlier file lemma for arbitrary unary block sizes. These fixed finite verifications can be made on numerals in EFA.

**Start and commands.** Use $p(x,y)=(x+y)(x+y+1)/2+y$ to pack the cursor and list, reserving $E(x,y)=2p(y,x)+1$ for the numerical rule code. Write $H(h)=E(0,h)$. At the cut the partial header gives $H(30)=931$. Ten blocks emit 100 values. After the forced comparison the first 98, of minimum 28, remain above the header and tail 49. The missing-cursor test installs virtual cursor one at the cost of one unit of packed list. The identity $p(x,y)-1=p(x+1,y-1)$ for $y>0$ increases those 98 values and the header by one and leaves $48=p(6,p(2,0))$. The initial mode observes zero. The next 100 nips observe the 99 shifted items and six. Reset hides two. The first regular epoch therefore has cursor two, hidden bottom three, empty ordinary list and zero top, cache and parameter.

Fetch from $p(u,p(e,w))$ leaves cursor $w$. With entering top $t$, cache $h$ and parameter increased by $e$ to $v$, tag zero observes $h$ and pops. Tag one sets top to $v$ if $h=E(t,v)$ and zero otherwise, clears the parameter, observes zero and pops. Tag $k+2$ emits $m=10(k+1)$ outputs $F_1,\ldots,F_m$ at $(a,b,c)=(k-j,v,h+j+1)$, $0\le j\le k$. Row ten contains $c$, forcing the comparison to miss. It discards $F_m$, the sole output which might violate the last-row guard. The new top and parameter are zero, the cache is $F_{m-1}$, and $F_{m-2},\ldots,F_1,H(h),t$ are prefixed to the old list. On a hidden-bottom pop, reset clears top and cache before observation, advances the cursor by the old bottom and increments that bottom.

**Halting gives an alarm.** Rows 2, 4 and 8 are the only implications. Their antecedents are even, and the nested consequent in row 8 has the same property. Thus the shape persists under detachment. Annotate top, cache and ordinary list by derivation pointers or $H$-wrappers of earlier such records. Successful comparison with a wrapper unwraps it. Otherwise the even antecedent has a derivation pointer and the comparison implements detachment. At an observed two the even value must have an actual derivation pointer. The launch was safe and the hidden bottom is cleared before observation. As in the transfer proof, each new row or detachment can be charged to a completed instruction. A halt at time $t$ therefore needs at most $t+1$ proof lines with fields bounded by $t+2$.

**An alarm gives halting.** A sweep is $\mathrm{AX}(0,0)$ followed by nine zero nips. Two sweeps and mode zero clear the registers and save the entering top. A sweep and mode $h$ promote the entering cache $h$. Clearing and promotion take 21 and 11 commands. Compile row $r$ by clearing, issuing $\mathrm{AX}(a+c-1,b)$ and using $m=10(a+c)$, $i=10(c-1)+r$. The guard gives $i<m$. Nip $m-1-i$ times, promote the desired value, then nip $i+1$ times. This costs $m+33$ commands. Detachment clears, executes the two premise words for $E(x,y)$ then $x$, nips and uses mode $y$. The overhead is 23 commands. A final sweep and two nips observe the derived two.

For a proof code $d$ in the eight-field unary convention, the transfer bounds

$$
 L=64(d+2)2^{d+1},\quad K=2^{2^{d+6+6L}},\quad N=8K^4
$$

still suffice. Reverse packing from three gives a cursor $k\le K$ greater than the length of the command word. At cursor $x$ the residual is at most $x/4$. The epoch has at most $2x$ blocks, creates at most $20x$ ordinary entries and takes at most $21x+1$ commands. Its starting cursor $X(n)$ obeys $n\le X(n)\le2n$ by the hidden-bottom recurrence. In the occurrence argument put $a=k+3$, $b=p(0,k)$ and $q=(a+b)(a+b+1)/2$. The triangular-interval estimate of the transfer proof gives $q\le X(q)\le q+b$. For every cursor in this interval the first tag is at least $k+3$ and its residual at most $k$. More than $k$ ordinary items are created, so the cursor is zero by the bottom pop. Subsequent starts reach $q+b=p(k+3,p(0,k))$ by epoch $N$. Its initial command leaves cursor $k$ above $10(k+2)$ entries, sufficient for the word without a reset.

The earlier 233 stages per block and 4,096 initial stages still suffice, since the word uses 183 letters and launch has 100 nips. Comparison retries restore the packed stack. With $J=2^{14}(N+1)^2$ and $Z=2^{2^{10+80J}}$, the transfer bound $Z^{12}$ on binary time therefore applies. These fixed-height bounds permit bounded induction on the history in EFA. An earlier halt suffices as well. This proves both directions of (C) in the same sense as the cited paper proof.

## Why ordinary consistency suffices for the numerical claim

Let $S=R_\omega$ and $M$ be the table above. By (C) and the arithmetic equivalences, EFA proves $\mathrm{Div}(M)\leftrightarrow\mathrm{Con}(S)$. In particular there is one fixed $S$ proof of $\mathrm{Div}(M)\to\mathrm{Con}(S)$. Work outside in $\mathsf{EFA}+\mathrm{Con}(S)$ and fix arbitrary $n\ge158,m$. Padding $M$ with unused states and renaming the halt destination to $n$ preserves its run. Nonhalting gives an elementary record of the first $m$ moves without a halt, including the empty prefix for $m=0$. A numeral verifier prints an $S$ proof of this finite fact.

Given an $S$ proof of $\mathrm{UB}(\bar n,\bar m)$, append the prefix proof, the padding theorem and determinism to obtain an $S$ proof of $\mathrm{Div}(M)$, hence one of $\mathrm{Con}(S)$. Verify that last proof on numerals to obtain an $S$ proof of $\Pr_S(\ulcorner\mathrm{Con}(S)\urcorner)$. Combine with the fixed formalized second incompleteness implication $\mathrm{Con}(S)\to\neg\Pr_S(\ulcorner\mathrm{Con}(S)\urcorner)$, as in [LT164 §2](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164.pdf). This produces an $S$ refutation. All operations on the proposed proof and the finite prefix are elementary, including recognition of numeral instances of the fixed formula $\tau$. The proof treats $n,m$ as variables, so it excludes every such proof uniformly.

Conversely an $S$ refutation proves the particular upper bound $\mathrm{UB}(158,0)$ by explosion. Consequently with (C) the numerical nonprovability assertion itself is equivalent over EFA to ordinary $\mathrm{Con}(R_\omega)$. No step infers the truth of a numerical upper bound from its provability. Ruling out a proof of the false existential halting statement is a separate soundness question.
