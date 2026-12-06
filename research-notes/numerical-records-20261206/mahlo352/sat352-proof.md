# A 352-state candidate for one Mahlo cardinal

The [literal table](machine.tm) has 352 working states and 704 transitions. Its SHA-256 is `8e50c6849d872092c40ba3121c35a7003c69bca13831a8ffc5bc582b59d8ae7a`. A shorter axiom reduces the EXTRA program from 348 to 321 instructions. Reordering conjuncts gives 353 states before SAT minimization. CaDiCaL reduces this fixed decoder to 352, and the physical compiler rechecks the quotient. The receipt covers 414 decoder contexts and 127 startup frames through step 149,047.

## An axiom on a set of transitive sets

Use the cover predicate $Q(F,t)$ defined in [COVER.md](cover-proof.md). The new axiom says there exist $k,S$ such that every member of $k$ is transitive, $k\in S$, and

$$
\forall d\in S\ \forall F\left[
 Q(F,d)\to \exists e\in d\
    (Q(F,e)\land e\ne\varnothing\land(d\notin k\to e\in S))\right].
$$

A Mahlo cardinal witnesses this in ZFC by the preceding [marked-level proof](cover-proof.md). In the converse direction the carrier $k$ can have nonordinal elements. In ZF let $\theta$ be the first ordinal absent from $k$. Such an ordinal exists by bounding ranks. Then $\theta\subseteq k$.

Suppose $F_0$ covers $\theta$ by finite sets of ordinals, with every $x<\theta$ in some block. Extend it to $F$ by adding $\{x\}$ for each $x\in k\setminus\theta$. Then $Q(F,k)$ holds: for the old blocks take their maxima, which belong to $k$, and for the new singleton at $x$ take $b=x$, using Foundation. At $d=k$ the marked rule supplies a nonempty $e\in k\cap S$ satisfying $Q(F,e)$. Every member of $e$ belongs to some block and thus to $k$. In particular $e$ is transitive and each of its members is transitive, by the hypothesis on members of $k$. Foundation now makes $e$ an ordinal. Moreover $e<\theta$: equality contradicts $e\in k$, and $e>\theta$ would give $\theta\in e\subseteq k$. For $x<e$ no added singleton contains $x$, so $Q(F_0,e)$ holds. The rule at the marked level $e$ also gives $P_1(e)$ for arbitrary covers (the membership guard there is vacuous). Thus $e$ is regular uncountable by the first-reflection proof.

These finite-block covers suffice. At $\theta=0$ the empty cover extended by singletons would force an ordinal $e<0$. For a successor $\theta$, the star cover at the last ordinal excludes every nonempty proper initial segment. At $\omega$ use the crossing matching, and at a singular limit use the disjoint matching from $\mathrm{cf}(\theta)$ to its cofinal tail. All are finite-block covers from [the first reflection](cover-proof.md). Thus $\theta$ is regular uncountable. For each club in $\theta$, the limit-source/successor-target matching from the [second reflection](cover-proof.md) forces the resulting regular uncountable $e$ into the club. The regulars below $\theta$ are stationary, and the constructible universe satisfies ZFC plus a strongly Mahlo cardinal. This proves the two ordinary source consistency implications. The [numerical-transfer audit](audit358-proof.md) describes the separate machine and EFA obligations, with this new source comparison substituted.

## Exact SAT objective

The arm mask retains 358 reachable raw states with 710 specified input arms at this decoder layout. For a fixed mask, states in the same class must agree on write and direction whenever both arms are specified, and their successors must share a class or both halt. Pair-variable propagation first rejects mutually impossible pairs until stable. The 35 surviving pairs receive Boolean equality variables. Transitivity clauses force a partition, and implications along each common specified arm enforce successor compatibility. For each raw index, a further indicator records whether it is the least index of its class. A totalizer bounds the number of classes. The constraints omit no pairs consistent with the specified arms: incompatible writes or directions and the forced-successor closure are necessary for every quotient.

Using CaDiCaL 1.9.5 via PySAT, the 352-state CNF was SAT. The compiler applied the class assignment, checked every specified transition, and replayed the bootstrap. The 351-state CNF was UNSAT, with 122 variables, 432 clauses and 91 conflicts in the solver report. This is an optimum among state quotients of this particular masked machine. Changing the formula, decoder layout, physical contractions, or admissible mask changes the optimization problem. The full solver encoding and 32-order comparison are included.

The same optimizer had reduced the earlier 358-state ordinal-carrier table to 357 states, with 356 UNSAT on that mask. The new gain combines a change in the mathematics with a different input to the exact optimizer.
