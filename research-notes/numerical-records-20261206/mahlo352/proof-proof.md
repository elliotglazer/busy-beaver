# A two-level closure sentence for one Mahlo cardinal

Let $T$ be ZFC plus the existence of one strongly Mahlo cardinal. Write $S$ for ZF plus the sentence below. The comparison uses ordinary first-order refutations with unrestricted cut. The two fixed interpretations preserve the natural numbers.

## The sentence

For a set $F$, write $R(F,x,b)$ if every $p\in F$ containing $x$ is a subset of $b$. Write

* $L(F,k)$ for $\forall x\in k\;\exists b\in k\;R(F,x,b)$.
* $C(F,d)$ for $\forall x\in d\;R(F,x,d)$.
* $D(k)$ for $\forall x\in k\;\exists y\in k\;(x\in y)$.

Put $P_0(d)\equiv d\ne\varnothing$. For $i=0,1$ let

$$
 P_{i+1}(k)\equiv D(k)\land
 \forall F\,[L(F,k)\to\exists d\in k\,(C(F,d)\land P_i(d))].
$$

The extra axiom says some ordinal $k$ has $P_2(k)$. The compiler tests ordinalhood by transitivity of $k$ and of each of its members. Foundation is a separate donor axiom. The empty ordinal satisfies $D$ but fails $P_1$ and $P_2$, as seen by taking $F=\varnothing$.

## The first closure test

ZF proves that for ordinals $k$, $P_1(k)$ holds exactly at the uncountable regular cardinals. For an uncountable regular $k$, assign to each $x<k$ the least witness $b_x<k$ to $R(F,x,b_x)$. The nonzero limit ordinals $d<k$ closed under the function $x\mapsto b_x$ form a club. Unboundedness follows by starting above any prescribed point and taking the supremum of an increasing sequence of length ω which dominates all images from each previous stage. Regularity bounds each stage and its supremum inside $k$. Closedness follows by taking limits of closure points. Such $d$ have $C(F,d)$. The construction uses the least witnesses, so no choice is required.

Conversely $D(k)$ excludes nonzero successors. For $k=\omega$ use $F=\{\{i,i+1\}:i<\omega\}$. Its rows are bounded and closure of any nonzero initial segment would imply closure under successor. For a nonzero limit $k$ with $\mu=\operatorname{cf}(k)<k$, choose an increasing cofinal $g:\mu\to k$ with $g(i)>i$. Form

$$
 F=\{\{0,\mu\}\}\cup\{\{i,g(i)\}:i<\mu\}.
$$

At $x<k$, any incoming edge has its other endpoint below $x$, there is at most one outgoing edge, and the seed edge supplies at most one further endpoint. These all lie in some $b<k$, since $k$ is limit. Any nonzero closed initial segment $d<k$ contains zero and hence contains μ. It then contains every $g(i)$, an impossibility. Every infinite ordinal that is neither a regular initial ordinal nor ω falls under this singular case, apart from the successors already excluded.

## The second closure test and constructibility

A Mahlo cardinal in $T$ satisfies $P_2$. For every locally bounded $F$, the club of closure points above meets the stationary set of inaccessible cardinals. Each such point passes the first test. This yields the identity interpretation of $S$ in $T$.

Conversely work in $S$ and choose $k$ as in the axiom. Since $P_1(d)$ implies $d\ne\varnothing$, $P_2(k)$ implies $P_1(k)$. Thus $k$ is regular uncountable. Let $A\subseteq k$ be club and put $g(x)=\min(A\setminus(x+1))$. Apply $P_2(k)$ to the family of edges $\{x,g(x)\}$ for $x<k$. A row is bounded because all incoming neighbors are below its index and it has only one outgoing neighbor. The resulting $d<k$ is regular uncountable by $P_1(d)$. Closure under the edges gives $x<g(x)<d$ for each $x<d$. Therefore $A\cap d$ is cofinal in $d$, and $d\in A$.

Every club of $k$ in $L$ is a club in the ambient universe. An ordinal regular and uncountable in the ambient universe remains so in $L$, since any counterexample in $L$ would also be a counterexample in the universe. Hence $L$ sees that $k$ is a regular uncountable limit of cardinals and that its regular cardinals form a stationary set. GCH in $L$ makes $k$ strongly inaccessible. In $L$, the limit cardinals below $k$ form a club, and intersecting with that club gives stationarily many strongly inaccessibles below $k$. Thus $L\models T$. Relativizing each proof line to constructibility interprets $T$ in $S$. The proof uses no choice axiom in $S$. For the customary equivalent definitions of Mahloness, see [Bagaria, section 15](https://www.math.uni-hamburg.de/spag/ml/MLSeminar/Slides/bagaria.introduction.pdf#page=21).

For uniform proof transport, each first-order line has a fixed relativization to $L$. The varying cases of Separation and Replacement use syntactic relativization of the input schema formula, followed by their ordinary fixed derivation templates for $L$. The additional large-cardinal axiom uses the single proof above. In the other direction the only extra case is a fixed derivation of $P_2$ from a Mahlo cardinal. These give proof transformations on finite syntactic refutations. This comparison uses no inference from external truth to unprovability.

## Machine evidence

`build.py` generates a literal 651-state two-symbol table and records the closed first-order formula. `native.py` reads that formula, expands its connectives into the Berkeley451 native grammar, and supplies the expansion to the existing physical compiler. The latter preserves the separately emitted Foundation axiom. It compares the instruction output to the intended formula using de Bruijn indices. With the shared-window backend the candidate has 386 states, 772 transitions, 460 checked decoder contexts, and a maximum zero-run of seven. The startup check reaches 127 dispatcher frames in 149,047 steps. Its receipt and literal table are `mahlo-cached-shared-receipt.json` and `mahlo-cached-shared-candidate.tm`.

The donor's native derivation search, axiom recovery and completeness arguments are the remaining dependencies for a theorem about this particular table. The donor's logical proof specializes its final step to Berkeley. Here that step instead uses the directly emitted closure sentence. No kernel theorem for the modified literal table or independent audit of an EFA proof printer accompanies this calculation. The single-Mahlo row was empty on the [logical-independence table](https://wiki.bbchallenge.org/wiki/Logical_independence) at inspection.
