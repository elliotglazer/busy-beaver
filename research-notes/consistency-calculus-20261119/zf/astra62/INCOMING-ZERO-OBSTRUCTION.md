# Incoming H2(h,0) has a model in ZF

Use the original six heads with H2 restricted to target binder zero. ZF proves consistency of this restricted calculus. The model uses ordinary coordinate-update quantifiers and a single irreflexive directed graph on N. Variable 0 ranges over N. Each positive variable i ranges over a finite nonempty set D_i of graph vertices. The sorts D_i are pairwise disjoint. M(i,j) uses the underlying graph, and E(i,j) is actual equality of vertices even across sorts. Thus every positive object has its identical copy in the anchor sort. The goal f=M(0,0) is false everywhere.

## Constructing the graph and sorts

At stage a>0 let P be the finite union of the earlier positive sorts. Exactly the edges with at least one endpoint in P have been specified. For each subset B of P the set of inactive x with {p in P : p M x}=B is infinite. Both properties hold at the initial empty stage.

Partition N by the truth values of x=p, x M p and p M x for every p in P. There are finitely many classes, and the class of each old point p is a singleton. For each union S of classes, choose two distinct fresh points c in infinite classes with incoming pattern S intersect P. The supply invariant guarantees an infinite class with this pattern. Make all choices distinct across all S. These points form D_a. Prescribe, for each selected c associated with S, its entire column

    x M c  iff  x belongs to S and x differs from c.

This agrees with every previously specified edge p M c by the choice of incoming pattern. For two newly selected points the column of the target determines their directed edge uniquely. Diagonal edges are false. Earlier columns already specify all edges from the new points into P. The only missing edges involving the new batch are from its points to the still-inactive points x. Within each old incoming-pattern pool outside the new batch, split the infinitely many remaining x into one infinite piece for each possible incoming pattern on D_a. Assign c M x according to that piece's pattern. This establishes the next stage's supply invariant. Minimal points, lexicographic finite orders, and cyclic partitions of infinite subsets of N make every choice deterministic in ZF. Take the union at omega and set all still-unspecified edges false.

Every sort D_a consequently has a globally empty column (S empty) and its two columns for S=N jointly cover N. For any earlier positive sort D_h it realizes every subset of D_h exactly as a column restricted to D_h, by choosing the union of the appropriate old singleton classes. D_0 itself supplies a column containing any point of any positive D_h: when that point enters the construction, infinitely many targets have its incoming bit set, and this bit stays fixed thereafter.

## Ranges and the guarded gate

Fix a positive relation code a and its pre-stage partition. Every variable name in its syntax is less than a by the tagged Cantor constructors (special code zero denotes truth). At fixed values of the positive variables, the truth of relation a as a predicate of coordinate 0 is constant on pre-stage classes. For atomic membership or equality at one anchor and one positive coordinate, this is exactly the class definition. Both anchor coordinates give either irreflexivity or true equality. Positive coordinates take old values. Implication preserves the property, quantifying a positive name takes a finite intersection, and quantifying 0 produces a constant. This is a structural induction for satisfaction in the final graph and makes no assumption that the incoming and outgoing types are independent.

In a guarded gate a differs from h,d. Its two vacuity implications are immediate under coordinate updates. For distinct d,h write R(p,z) for the coded relation after updating both coordinates. A sufficient condition for a candidate column C and a fixed pointed assignment (p0,z0) is:

1. If R(p0,z0), then z0 belongs to C on sort h.
2. Every z in C on sort h has some p with R(p,z).
3. For each u with a nonempty fiber {v : R(u,v)}, some w in that fiber belongs to C on sort h.

Indeed the second clause supplies the witness for the first existential inside the outer universal over h. In the inner universal over d, whenever R(u,v) holds, the third clause supplies w with R(u,w) and w in C. This works regardless of the intervening subset-comparison antecedent. This is exactly the nesting displayed by decode_star.py. When d=h there is a single unary predicate R. For z in C with R(z) choose p=z, and any nonempty R needs one witness w in C with R(w). These are the same conditions with one nonempty unary fiber. Raw collisions emit truth.

For h=0<a let S be the projection of R onto D_0 (its unary truth set if d=h). Each fiber is a union of pre-stage classes, even if d>a, because then R ignores d. The same is true of S. Choose one of the two columns S minus {c} with c distinct from the pointed z0. This gives conditions 1 and 2. If the removed c belongs to a nonempty fiber, its pre-stage class is infinite and lies wholly in that fiber, so another witness remains. This gives condition 3.

For 0<h<a choose a column whose intersection with the finite D_h is the exact projection. For h>a>0 the relation is independent of h. If its projection is empty, use the empty column. Otherwise the projection is all D_h; choose a column containing the pointed h-value using the two columns for N. Every nonempty fiber is all D_h, so the pointed h-value works as w throughout. These choices include the unary d=h case. For a=0 both h and d are positive and R is truth. Choose an anchor column containing the pointed h-value and use that same value for every w. Thus the full original raw gate holds for every accepted triple.

## Calibration

Truth, the implicational tautology rho8, universal distribution H1, commuting-coordinate H5, and H6 hold under ordinary coordinate quantification. For H6 a d-variant's d-variants include the original assignment. H3 and H4 are substitution implications for genuine equality in the shared graph. H2(h,0) holds by choosing the current h-value at coordinate 0, including h=0. MP and GEN preserve truth at all assignments. ZF defines the nonempty assignment space by the least elements of the finite sorts, defines satisfaction by recursion, and inducts on finite derivations. The falsity of f then gives the claimed internal consistency proof. The model also validates any additional diagonal H2(h,h). If ZF is consistent, the second incompleteness theorem excludes a ZF-internal equivalence between this restricted refutation predicate and ordinary ZF inconsistency.
