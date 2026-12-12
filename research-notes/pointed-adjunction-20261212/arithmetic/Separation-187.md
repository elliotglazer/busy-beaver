# A model of bounded arithmetic with a Q-refutation but no 187-state halt

Consider the [187-state binary blank machine](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pointed-adjunction-20261128/machine-187.tm), SHA-256
`58241af4b9ce93fb5c01c47ecd6df519cf1fbdb6efd9b4f5d0195213efb2785f`.
Let $E=I\Delta_0+\exp$ and $B=I\Delta_0+\Omega_1$. Write $H$ for existence of a written first-halting history of this machine, $Ref(Q)$ for ordinary first-order inconsistency of Robinson Q. Throughout we allow arbitrary cuts and use ordinary binary proof codes and complete histories. In particular the bit size of a history of $T$ steps is at least $T$ up to a fixed additive constant. We prove at paper level

$$ B\nvdash Ref(Q)\longrightarrow H. $$

In fact there is a model of $B+\neg Con(Q)+\neg H$. In the other direction $B\vdash H\to Ref(Q)$, and $E\vdash H\leftrightarrow Ref(Q)$. Neither the negative result nor the extraction argument uses completeness of the machine's proof search. They use only what a supplied halting history must contain.

## A short-history obstruction

Here $|n|$ is binary length, with $|0|=0$. Fix a conventional Q proof predicate in which explicit ordinary proofs have their usual bit sizes and polynomial-time verification. One may take proof lines with pointers to earlier premises, binary variable names and a fixed finite axiomatization of Q. Conversion to tree sequent proofs with cuts gives polynomial written size in the input proof length. First take universal closures of the earlier lines, opening each at fresh parameters when needed. This preserves the side conditions of generalization. Carry those closed lines as assumptions in the local sequents and cut off the latest available assumption first, using just one copy of the derivation of that assumption from its predecessors. No cut elimination is used.

Suppose $E$ verifies that a supplied halting history of length $T$ yields an ordinary Q-refutation of **bit length** at most $P(|T+2|)$ for some fixed polynomial $P$. Then $B$ cannot prove the displayed implication.

Indeed, by [Wilkie and Paris, as reviewed by Buss, §4.3](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61), $E\nvdash Con(Q)$. Choose $M\models E+\neg Con(Q)$. In $M$ take a shortest Q-refutation $p$, of bit length $n$. Existence of a shortest one uses ordinary bounded minimization below a supplied code in $E$. The length $n$ is nonstandard since every standard purported refutation fails its finite proof check. Take the external initial segment

$$ K=\{x\in M:\ |x|\le n^k\text{ for some standard integer }k\ge 1\}. $$

It is closed under addition, multiplication and smash, since the bit length of $2^{|x||y|}$ is $|x||y|+1$. All basic bounded formulas are absolute on this initial segment. Bounded induction follows by taking a least counterexample below any supplied counterexample in $M$. The power witnesses give $\Omega_1$, so $K\models B$. The proof $p$ and its polynomial-bit checking arrays belong to $K$. Thus $K\models Ref(Q)$.

If $K$ has a full halting history, that same history passes its checks in $M$, with $T\le n^k+O(1)$ for some standard $k$. The assumed bound in $M$ gives a Q-refutation of length at most $P(k|n|+O(1))<n$. This uses only the elementary domination of each fixed polynomial in $|n|$ by $n$ for sufficiently large $n$, provable in $E$. This contradicts minimality in $M$.

For the argument it is essential to bound the size of the **extracted proof**. A large running time for one particular compiler, by itself, would not exclude another way to halt. The next computation applies to every possible halting history.

## The stack accumulates across complete candidates

Use the [register and physical checks](../b/B187.md) and the [scheduler equations](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/bb191-independence-20261128/pa/191-runtime.md). Put $p(a,b)=(a+b)(a+b+1)/2+b$, with second projection $r$. Fresh candidates have seeds $2,3,4,\ldots$. A command with seed $s=p(a,b)$ branches as follows. If the continuation $u$ is positive the next seed in this candidate is $u-1$. A zero continuation ends the candidate.

| Tag | Command | Continuation $u$ | Lower bound for stack depth change |
|---|---|---|---|
| $0$ | SHIFT | $b$ | $-1$ |
| $1$ | MP | $r(b)$ | $0$ |
| $\ge2$ | AX | $r(r(b))$ | $8$ |

Only completed, nonhalting commands are counted in this table. The depth $D(w)$ counts second projections of the numerical stack $w$ until zero. It satisfies $D(w)\le |w|$, since $p(v,w)\ge 2w$ for positive $w$. SHIFT pops one element, with default zero. MP retains the stack or pushes zero. For AX, the [independent symbolic check](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/bb191-independence-20261128/pa/191-register-check.cjs) gives the following nine entries, newest first.

$$ head_6,\ldots,head_1,\rho,U(d,h),t. $$

Here $U(d,h)=4p(h,d)+2>0$. A zero $t$ pushed on an empty stack may vanish numerically. The next push is strictly positive even in that case, and the seven pushes after it all count. Thus AX adds at least eight, on either guard outcome. The stack persists at candidate boundaries.

## A prefix sum proof

Define $f(s)$ by adding up the indicated lower bounds over the formal candidate with seed $s$, ignoring detection. Define $g(0)=0$ and $g(u)=f(u-1)$ for $u>0$. The recurrence is well founded since $u\le s$.

$$
 f(p(a,b))=
 \begin{cases}
 -1+g(b)&a=0,\\
 g(r(b))&a=1,\\
 8+g(r(r(b)))&a\ge2 .
 \end{cases}
$$

Put $F(N)=\sum_{s<N} f(s)$. For seeds below $N$ let $n_0,n_1,n_A$ be the numbers of first tags of the three kinds. We claim

$$
 F(N)\ge -2N,\qquad F(N)\ge 6n_A-3n_0-2n_1 .
$$

The key counting fact is that on any prefix of Cantor codes the second projections are a concatenation of blocks $0,1,\ldots,d$, with the last block possibly truncated. This follows by partitioning into diagonals of constant $a+b$. Applying $r$ again retains the property, by subdividing every block. Also, if we restrict each diagonal to $a\ge2$, the surviving $b$'s still form an initial block starting at zero. For fixed $a=0$ or $a=1$ the list of $b$'s over all those diagonals is itself an initial block.

Now suppose the first inequality holds at all smaller arguments. On any such block of length $m\ge1$, the sum of $g$ is $F(m-1)\ge-2(m-1)\ge-2m$, with $m-1<N$. Apply this separately to each of the three tag lists of continuation values. This gives the second inequality, including at small $N$. For $N\ge4$ we have $n_A\ge1$ and $n_0\le n_A+2$, since every zero tag from diagonal two onward is preceded on its own diagonal by at least one AX tag. Hence $8n_A\ge n_0$, which proves the first inequality. The four initial sums for $N=0,1,2,3$ are $0,-1,-1,-3$.

Since $n_0,n_1\le 1+\sqrt{2N}$, we have

$$
 F(N)\ \ge\ 6N-17(1+\sqrt{2N})\ \ge\ N\qquad(N\ge64).
$$

These are elementary estimates in $E$. Each candidate has at most $s+1$ commands, so $|f(s)|$ in the sense of absolute value is at most $8(s+1)$. The signed tables and partial sums up to $N$ take $O((N+1)\log(N+2))$ bits. All the inductions just used are bounded inductions on such arrays. The square-root inequality can equally be checked by squaring nonnegative integers.

## Extracting a proof polynomial in the bit length of elapsed time

Suppose the first halt is in candidate $N$ at time $T$. At entry to that candidate all candidates $2$ through $N-1$ have completed. Thus

$$ D(w)\ \ge\ F(N)-F(2)=F(N)+1. $$

The unary stack register at that boundary is at most $T+2$ by the physical simulation. Consequently $N\le 64+|T+2|$. The entire history contains at most $(N+2)^2$ commands up to and including detection, since positive continuations strictly decrease the current seed. This bound concerns commands, not individual arithmetic operations.

The [annotated extraction](../b/B187.md#extracting-a-short-explicit-proof) uses constantly many new native proof lines per command. Each numerical field, even for an intermediate fixed head calculation, has value bounded by a fixed polynomial in $T+2$, by the register equations. A nonzero constructor $4p(v,t)+j$ is at least $2m^2$ for $m=\max(v,t)>0$. Its bit length is therefore at least twice that of $m$. Stop the expansion at zero, including the collapsed implication of two zeros. In a binary parse tree with this halving bound, a field of bit length $L$ has $O(L+1)$ nodes. Writing the variable indices in binary also gives polynomial size in $L+1$. Even if variable names are written in unary, first renumber the distinct labels in the whole extracted proof injectively into an initial segment. This preserves all equalities of labels and binding, since the code tests are checked before translation.

The [finite relational interpretation](../b/finite-U.md) prints an ordinary Q proof of contradiction from these lines. It uses just logic, three fixed set-theoretic sentences and their fixed translations. The old gate is interpreted using **positive** membership. On each line it uses a fixed number of propositional or quantifier derivations, equality substitutions by structural recursion and universal closures on at most the variables of the displayed formulas. Keep earlier proofs by reference. All these operations cost polynomially many bits in the total written native size, with fixed exponents. The computation that reads the supplied history may take much longer than its final output. Witnesses and verification arrays for that computation are bounded by elementary functions of the input to $E$.

This yields the polynomial $P$ in the obstruction, including for nonstandard histories. The obstruction proves the claimed nonimplication in $B$. This does not affect the [B numerical bound](../b/B187.md#the-numeral-conclusion). That proof needs only the implication on a suitably shortened cut.
