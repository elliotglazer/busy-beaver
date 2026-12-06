# A 354-state weakly compact candidate

The [transition table](machine.tm) has 354 working states and 708 arms. Its unique halting arm reads 1 at state 156. SHA-256 is `2de676f95a2c4c19f242b86023a2eb78ef51b6e9ef8c4dc15844d0473451d307`.

## The revised sentence

Put E(F,x,y,c) if a member of F contains x, y and c. There is a set I such that, for every u, some K in I satisfies the following conditions.

* If u belongs to I, then u belongs to K.
* For every F there are t in I and a set H. Every x in K belongs to some y in H intersect K. For every x,y in H, if E(F,x,y,c) holds for some c in I, then E(F,x,y,t) holds.

The same set I supplies color tags and witnesses K. The predicate says which pairs need a color on the chosen H; it dispenses with WC360's test that every pair on K is covered. The decoder emits a fixed first-order sentence in membership using 297 native operations. Its guarded ZF schema and Foundation output are inherited from the donor. Source `local-ladder-zf`.

Work first in ZFC with a weakly compact κ. Take I to be the countable set of ordinals κ·(n+1) for n in ω. If u belongs to I take K to be its successor in this list. Otherwise take K=κ. In both cases K has cofinality κ. Fix a cofinal subset X of K of order type κ. For F, color a distinct pair x,y of X by the first t in the list for which E(F,x,y,t) holds, or by an extra symbol if there is no such t. Weak compactness for countably many colors gives a homogeneous X′ of size κ, still cofinal in K. If its color is a genuine t, the same t works for diagonal pairs because each vertex belongs to a two-vertex edge bearing t. If its color is the extra symbol, partition X′ according to the first eligible tag on the diagonal at each vertex, with the extra symbol for an empty diagonal. Regularity gives a class H of size κ. Choose its common tag t if there is one, or any t in I otherwise. All distinct pairs on H have no eligible tag and the diagonal tests hold. This proves the revised sentence.

Conversely work in ZF with this sentence. The existential witness K shows I is inhabited. Taking as u any member of I produces a nonempty K in I satisfying the second clause. Every element of I is a member of a further element of I by the first clause, so I has arbitrarily many higher ranks above rank(K). Taking any F yields an H witnessing that every x in K belongs to some y in K. The supremum of rank[K] is therefore a nonzero limit ordinal.

For this K, the WC360 argument applies directly. Whenever F covers every pair of vertices in K using tags in I, its output H intersect K is strictly cofinal by membership. Every pair in H intersect K has an eligible tag by coverage, hence has the same available tag t. In particular this holds for the triples encoding an arbitrary countable coloring on the cofinality of the rank supremum, including the repeated-coordinate pairs. The disjoint sets of tags of progressively increasing ranks require no choice. This proves the cardinal partition property in ambient ZF, and Scott's theorem gives the desired weakly compact cardinal in L. The ordinary proof translations and numerical EFA+Con(T) argument are as in the [WC360 paper](wc360-proof.md). A separate kernel proof and an EFA proof of the full halting equivalence remain open.

## SAT and physical replay

The original WC360 source gives 359 states under CaDiCaL alone. The revised sentence gives 355 with the donor's greedy quotient and 354 with CaDiCaL. After restricting the revised decoder and runtime to certified live arms there are 359 source controls and 26 potentially compatible pairs. The solver assigns pairwise equalities, enforces transitivity, propagates equalities to live successors, and counts the eliminated states. The emitted projection satisfies all 713 live row equations. CaDiCaL returned UNSAT at 353 for this exact formulation on this particular register tree. This lower bound has no implication for a different program, layout or decoder simulation. Solver and encoder · CNF at 353 · Projection and live arms.

The build checked 412 decoder configurations and all 127 startup frames through step 149047. The separate byte reader confirmed that all 354 working states are graph-reachable and checked every live arm of the projection. Flipping the first write bit makes that check fail as expected. Twelve further balanced layouts produced 358 to 363 states, and three other layout modes produced 370, 372 and 414 states. Moving the bounded quantifiers and reordering conjunctions produced further 354-state ties. Physical receipt · Byte-level verifier.

To reproduce, run `python -B lc-weakly-compact/sat.py --variant local-ladder-zf`, then `python -B lc-weakly-compact/check-sat.py local-ladder-zf-cached`. The solver path can be supplied in `CADICAL`.
