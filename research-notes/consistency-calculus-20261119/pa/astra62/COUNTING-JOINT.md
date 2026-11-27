# Bounded joint congruence for the PA calculus and a complete Counting-style source

The shared layout has 6,337 primitive register instructions and its trimmed two-symbol table has 353 graph-reachable working states. The same counter program in the first tree layout used 431. The accepted ordinary-PA machine remains PA196. This transfer includes the proof rules, dispatcher, goal test, axiom emitter and signed startup. The 353 table has finite physical checks; it has no independent unbounded physical certificate.

## One congruence family

Let G(x,y) denote the global numeric equality of the unary descriptors x and y, C(x,y) their composition, and I implication. The unchanged projection and Euclidean rows give G(x,x), symmetry under a local hypothesis and transitivity. Restricted rho gives implicational deduction. None of these steps invokes either composition congruence (see STABLE16.md and the root's seventeen symbolic certificates).

The J-point handoff's joint premise carries over as

    G(a,u) → (G(c,b) → G(C(a,c),C(u,b)))       for u ≤ a.

From the old separate congruences this follows even without the bound: under the two assumptions, first change the left operand with right operand c, then change the right operand with left operand u. Conversely, put u=a and discharge G(a,a) to recover the argument congruence. To recover function congruence for x,y, set c=b=h. Put the numerically larger of x,y into a and the smaller into u; reverse both equalities by the Euclidean rule when needed. This is a syntactic, primitive-recursive proof constructor; PA proves its case split on the raw codes. No implication from pointwise arithmetic E to global G is used.

Counting's read4 consumes the saved u and leaves a=u+delta in its place. Substituting a for both occurrences of u in the joint row yields only its argument specialization. For example with a=3,u=1, the emitted first premise must be G(3,1)=88 for this codebook, while G(3,3)=163. Nor may two freshly read, unchecked copies of u be used: with first u=a=e, second u=F, and b=c=e, both premises are true but C(e,e) and C(F,e) are different numerical functions.

The cheaper literal emitter specializes the two cases of the joint proof and avoids a fourth register. For a≤b it emits G(a,b)→G(C(a,c),C(b,c)); for a>b it emits G(a,b)→G(C(c,a),C(c,b)). For a<b either congruence direction is available by exchanging a,b and applying symmetry to premise and conclusion. The a>b case is the reverse. For a=b the conclusions are instances of the independent reflexivity theorem and weakening supplies either conditional. Every emitted row is itself an old row. The substitutions needed in the forward proof are all realizable with u=0 and delta=a. Thus the fifteen new families (plus the separately emitted rho) have exactly the previous deductive closure, preserving every ordinary induction parameter.

The compare loop removes one unit from R4 and R5 at a time, counting successes in R6. If R4 reaches zero first it leaves R7 zero. If R5 runs out after the tentative R4 decrement, the program restores the extra unit and sets R7 to one. Restoring matched units from R6 recovers both original values. One test of R7 selects the appropriate pair of compositions and returns R7 to zero. Both branches share the G(a,b) prefix, the final global-equality constructor and the implication. The published scratch-register discipline is preserved.

## Numerical coding and commands

Write K for Cantor pairing in the native orientation. The concrete raw codes are

    I(x,y)=5K(x,y)
    C(x,y)=5K(x,y+1)+1
    J(x,y)=5K(x,y+1)+2
    G(x,y)=5K(x,y+1)+3
    d(x)=5K(x,1)+4
    It(x)=5K(x,2)+4

Atom codes fst=1, snd=2, F=3, eq=4, succ=6 and impl=7 avoid every constructor. Residues 1,2,3 reserve coordinate zero; the two residue-4 axes have distinct second coordinates 1 and 2. Raw 0=I(0,0) is interpreted as constant truth, as before. Interpret all other raw atoms by the old default. The rho comparison uses numeric domination of both children by 5K. Its all-zero instance is derivable. The stable true descriptor for the forward graph proof is I(F,F). The concrete graph semantics, iteration and least-counterexample construction transfer by finite substitution into the existing PA proof translations. These coding changes have no effect on the root's stable-environment proof.

The only new proof command uses the R4 branch of the old NIP/SWAP dispatcher. At 0 perform NIP and at 1 perform SWAP as before. At h+2, the second positive decrement leaves h in R4. Push R4, add the coordinate offset, combine the saved t and h+1 using 5K, add residue 1, clear R4, and jump to normal refill. This replaces top t by C(t,h), keeps the entire stack and cache and returns parameter zero. It implements theorem-level right composition. Adding an axiom t→C(t,h) instead would be unsound: for t=fst and h=F at environment K(1,0), t is nonzero while C(t,h) is zero.

A command word building t from arbitrary top/stack/cache and parameter zero can now append MP(h+2) (the old name of the mode-selection tag) to build C(t,h) with the same saved stack. The new branch bypasses the cache observation, so abstract checked observation for this tag must require s.param+argument≤1; stating that every positive mode checks the old cache would be false. The uniform detecting word uses only the preserved modes 1 and 0 after resetting and building goal. It therefore still detects goal 3.

Each AX batch now pushes sixteen entries including rho. The last schema is first projection G(C(fst,J(a,b)),a), independent of c. Its numerical code strictly exceeds b, even at a=0; the post-batch comparison b=I(last,a) always fails. All other rows are retained by reverse.tail. The last projection instance can be extracted from the first of two batches by taking c=1. On an empty-tail AX the automatic NIP removes one of the fifteen retained values, so fourteen additional NIPs complete the uniform sweep. Two sweeps and mode(0) reset arbitrary input, including arbitrary parameters. The old minor/major/MP builder then applies unchanged, as do the cofinal command words and the three signed cold AX batches. The first cold batch enters with R0=-1; neither the new emitter nor GEN accesses it. The unbounded source-level argument uses the existing Counting macro contracts with the radix-five inner loop replacing the radix-two loop, and the reinterpreted mode branch described above.

## Costs and tests

Native 2K with an odd-tagged packing searched 50,220 configurations and cost a projected 8,072 leaves. The direct radix/search family tried 75,264 choices, and the offset search examined 52,848 more. Its selected radix-five 16-family program assembled to exactly 6,469 leaves (417 trimmed states). The joint specialization reduced the total by 132 leaves. The first complete layout cost 431 trimmed states; repeated chronological macro pairs reduce this to 353 with identical normalized control and decrement halt flags. The final table has SHA-256 504c13151a7d4e621018fb356a494d3a442b7eae135a7e6b8a354d5b9fe3bfd6; the final source has SHA-256 8441756fdadf3e7c19582b4f573e0c3580bed29c76f279e43c725d2bc49f581b.

counting_joint_check.py checked all 15,601 finite decoder cases, 256 numeric compare/restore pairs, 147 GEN cases, and eight NIP/SWAP cases including goal hits. Blank execution reached the first AX at literal step 16,817 and the exact gap-55 boundary at 58,629 (source step 98, PC118). Three hundred complete instruction returns agreed. The 327 distinct source subtrees and the measured 353 literal states show the present layout bottleneck. These figures give no unrestricted lower bound for ordinary-PA consistency.
