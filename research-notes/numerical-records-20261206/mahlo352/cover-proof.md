# Mahlo via covers

The 367-state table has 734 transitions. Its extra axiom says that some ordinal $k$ satisfies $P_2(k)$. Write

$$
 Q(F,t)\ \equiv\
 \forall x\in t\;\exists p\in F\,
 \bigl(x\in p\ \land\ \exists b\in t\;\forall y\in p\;(b\notin y)\bigr).
$$

Let $P_0(d)$ mean $d\ne\varnothing$. For $i=0,1$ put

$$
 P_{i+1}(t)\ \equiv\
 \forall F\,\bigl(Q(F,t)\ \longrightarrow\
       \exists d\in t\;(Q(F,d)\land P_i(d))\bigr).
$$

For an arbitrary member $p$ of a cover, its members may be any sets. On the special covers made of finite sets of ordinals, a witness $b$ simply bounds all elements of $p$ from above, allowing equality. Thus $Q(F,d)$ on these covers says that each $x<d$ lies in some member of $F$ whose maximum is below $d$.

## The first reflection

For ordinals $k$, $P_1(k)$ holds exactly when $k$ is regular and uncountable. For a regular uncountable $k$ and $Q(F,k)$, assign each $x<k$ the least $b<k$ for which an appropriate $p$ exists. Every nonzero limit point closed under this bounds function satisfies $Q(F,d)$ using the same bounds and witnesses. Those points form a club. This direction works with arbitrary covers in ZF.

The following counterexamples cover all other ordinals.

* For $k=0$ the antecedent is vacuous for every $F$ and there is no $d<k$.
* For $k=m+1$ use the cover by $\{x,m\}$ for $x<k$. A nonempty proper initial segment contains zero, and every member of the cover containing zero also contains $m$.
* For $k=\omega$ take the disjoint pairs $\{0,2\}$ and $\{2n-1,2n+2\}$ for $n\ge1$. They partition $\omega$. Every nonempty finite initial segment contains a member whose partner lies outside. The first pair crosses the cuts at 1 and 2. The other pairs cross all subsequent cuts.
* For a nonzero limit ordinal with $\mu=\mathrm{cf}(k)<k$, choose pairwise distinct $g(i)>\mu$ for $i<\mu$, cofinal in $k$. Use the pairs $\{i,g(i)\}$ and singleton blocks for points outside their union. Every nonempty $d$ with $Q(F,d)$ would contain $g(0)>\mu$, hence every $i<\mu$ and every $g(i)$. No proper initial segment does. The argument applies also to limit ordinals which are not initial ordinals.

## The second reflection

$P_2(k)$ implies $P_1(k)$ since $P_1(d)$ implies $d\ne0$. In ZF, given a regular uncountable $k$ with $P_2(k)$ and any club $C\subseteq k$, use the following matching. The limit ordinals $x<k$ are the sources. Index them in increasing order and assign distinct successor ordinals $h(x)$ strictly above the first element of $C$ above $x$. At any stage the previous targets are bounded in $k$, by regularity, so one can take the least successor above these bounds. The pairs $\{x,h(x)\}$ are disjoint since targets are successors. Add singleton blocks for all remaining points. Interpret zero as a source or simply leave it a singleton; neither choice affects the argument.

Take $d<k$ given by $P_2$ for this cover. By the first reflection $d$ is regular uncountable, so limit ordinals are cofinal in $d$. For each such source below $d$, the unique block containing it must have maximum below $d$. The corresponding point of $C$ lies strictly between the source and the target, giving $\sup(C\cap d)=d$ and $d\in C$. Thus the uncountable regulars below $k$ are stationary. As proved in [the source comparison](proof-proof.md), $L$ then satisfies ZFC with a strongly Mahlo cardinal. Conversely, a strongly Mahlo $k$ witnesses $P_2$ by the club of closure points for the least-bounds function in the first paragraph. These are fixed first-order interpretations between the source theory and ordinary ZFC plus one Mahlo.

## Physical checks

The [subsequent audit](audit358-proof.md) checks the singular and club arguments, compares the decoded emitter with a separate formula transcription, and states the EFA numerical deduction and its inherited implementation obligations.

### The 358-state presentation

The smaller machine emits a single reflection rule. Choose an ordinal $k$ and a set $S$ containing $k$. For every $d\in S$ and every $F$ with $Q(F,d)$, require a nonempty $e\in d$ with $Q(F,e)$ such that $d\notin k$ implies $e\in S$. Each marked ordinal below $k$ then satisfies $P_1$. At $d=k$, Foundation gives $k\notin k$, so the witness is marked and satisfies $P_1$. This proves $P_2(k)$. Conversely, given $P_2(k)$, take $S$ to consist of $k$ and all ordinals below $k$ satisfying $P_1$. The defining rule holds at $k$ by $P_2$ and at all the other members by $P_1$. Separation constructs this particular set $S$ in ZF.

Seed 9 of the conjunct-order search rewrites conjunctions using their commutativity in classical first-order logic. The source test compares the emitted formula with that reordered target. The 358-state table has 716 transitions and SHA-256 `057948b5dedec407b60972e08d4e8a282f1ef921b304b846d64938fb39ad3146`. Its receipt records 425 verified decoder contexts, 348 source operations, and 127 bootstrap frames. To regenerate from the pinned Chang checkout, run `python -B native.py CHECKOUT --backend shared --serial cover --marker --ordering 9` from this directory. Thirty-two further merge orderings on the same source retained the 358-state count.

### The 367-state presentation

The source is the `cover` case of `serial` in native.py. The formula decoder rereads the packed instruction output and compares its bound variables against the source. The receipt records 439 checked decoder contexts, 127 bootstrap frames and 149,047 startup steps. The transition table hashes to `0964ea93ee7e28b7a126e39bb133beb7f99bd199731e38ac0467a5aede730a71`. The general donor dependencies and proof status are described in [the original comparison](proof-proof.md).
