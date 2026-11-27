# Exact EFA303: an elementary bound for the persistent-store scheduler

Date: 2026-11-27. Author: EFA lane. Status: new conventional quantitative proof, submitted for independent review. No Lean claim. No table or frozen source has changed. This closes the execution-bound proposal, subject to review, separately from the still-open ordinary-EFA-to-raw-calculus proof conversion.

## 1. Endpoint and pinned inputs

The exact binary blank machine is machine.tm, SHA256 9f41472f17b4954da3750a1e027c2143e9a93ccb01280dd8d6974ff7b27f8571: start 0, 303 working controls, terminal 303. Source S has 6513 sites and SHA256 f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc. The actual 8278 runtime contracts are pinned at 19c3f6a9781cf9639e91bcaee66955f8a8d7734092b8982ab9f22903c8b2e1fb. Command proof 4b1b9bca90cfbb51577908b143f54eb97c5abbdc7b9a40605c02e36adc6b6340 and scheduler proof c29244827cab276479f18058a204426c40d7b81486f38d392d10c13f1f8725f0 provide the exact arithmetic interfaces used below. These statements have prior conventional independent reviews; their old text includes historical pending labels.

Let RawRef(p) check an explicit finite list of proofs in the frozen numerical calculus: zero, dummy2, one of the nineteen axiom families with three raw parameters, the guarded-search bridge 7324 as the calculus axiom, or MP from earlier lines. The final formula is 1. Each code is printed as an ordinary binary integer. PREDICATES.md fixes an explicit flat list codec; below its numerical code p bounds the number of lines and every numerical field. A tree-coded derivation and this list presentation have elementary proof transformations: a supplied tree gives a list directly, and a list of at most p+1 lines unrolls to at most 2^(p+2) nodes. This concerns numerical raw formulas, not an alternative notion of ordinary EFA consistency.

The quantitative claim established here is:

    EFA1 proves RawRef(p) -> exists h FH_303(h),

with the explicit elementary bound below. A reverse full-history-to-raw-proof bound is also supplied. The complete desired ordinary Con(EFA1) equivalence additionally requires the ordinary/raw calculus transport; that is not asserted by this note.

## 2. All command fields and counters remain controlled

At a clean boundary the source registers are [n,t,w,0,d,h,0,0,l]. For a fresh candidate n, the first seed is n; a positive continuation l has seed l-1. Every pair-decoded component is at most its seed, and the next positive pointer strictly decreases. Thus executing candidate n uses at most n+1 command invocations. The store is not reset between candidates.

A command performs exactly:

- AX(c,x,y): put D=d+x,H=h+y; push the fixed nineteen axiom heads, dummy2, and old t onto w by 21 nested Cantor pairs; new t is 0 or 7324 and new d,h are zero.
- MP(x): put y=d+x; either produce (y,pair(0,w),y,0) or (0,w,y,0), according to the literal comparison 4pair(t,y)=h.
- Shift: halt if t+h=1; otherwise produce (h,snd(decode w),d,fst(decode w)).

The formula constructors are numerical 4pair(a,b)+r for r in {0,2,3}; addition and Cantor decoding are the other variable arithmetic. In particular raw code 21 denotes exponentiation *in the object calculus*, but the search never evaluates that function. Similarly a nested raw SUM description is treated as syntax. These are fixed-degree polynomial operations on raw codes, not variable-height exponentiation of their values.

The actual source has a fixed loop program implementing those operations. Merely bounding the output store is not enough; the following paragraph bounds all temporary registers and source time too.

## 3. A uniform bound for every small source block

Put F(Y)=2^16 (Y+1)^4. At a block entry assume every register is at most Y and the scratches required by its interface are zero. Every one of the following blocks takes at most F(Y) source instructions and keeps every register at most F(Y): push, cons, additive copy, incT, additive reader, the fetch prefix, the guarded bridge, the MP comparison, and the Shift drain/guard. Exits may include the actual halt or a specified branch exit.

Here are the loop bounds, derived from their literal rows rather than from a fixed sample.

1. A seven-row copy drains its input to the destination and scratch, then restores the input. There are at most 7Y+2 transitions and all registers are at most 2Y. A single increment is smaller.
2. In a fourteen-row reader the main input is decremented once on each outer iteration, and hence there are at most Y outer iterations. Its two scratch counters name a triangular row and a residual; each is at most Y+1. The only inner transfer drains one scratch to the other and has at most Y+1 iterations. Restoration and additive output drain these counters. A bound 32(Y+1)^2 covers all source instructions, while values are at most 2Y+1. This proves a bound for arbitrary input codes, not only exact pair encodings. The partial reader in cons is the initial eleven rows of the same operation.
3. A nineteen-row push first drains the old top and old stack into the two work registers. The triangular loop then has a counter initially at most 2Y, reduced by one at each outer turn. Each intervening transfer has at most 2Y steps. The accumulator is at most (2Y+1)^2, including the initial residual. The final drain is of that size. A bound 128(Y+1)^2 covers its instructions and values.
4. Cons first decodes the old stack (the preceding reader bound). Its saved head and top are at most Y. The same triangular pairing loop has initial counter at most 2Y, and the last loop transfers the accumulator four times to top. Its total instructions and values are at most 512(Y+1)^2. The saved-stack invariant used by the semantic proof identifies the output with 4pair(saved,top); the quantitative bound also applies to any raw stack code.
5. Fetch prefix consists only of a possible decrement of the continuation, a drain/copy of n, and restoration of n+1. Its exact long branch is 7n+4 source steps. Selector decoding is one reader and two decrements. Bridge and MP guards consist of drains/copies/comparisons of fixed registers. Every comparison consumes at least one remaining input on each repeated turn. Shift's drain has exact length 6t+7h+3, followed by at most 2(t+h)+7 guard steps or the fixed halt branch; its stack pop is a reader. The largest temporary sum here is bounded by a fixed small multiple of Y. All are below F(Y).

The displayed constants are intentionally loose. All reference macro rows are re-resolved directly from the exact source tree by resource_audit.py. The 1031 consecutive emitter blocks match the literal macro signatures. Their types are 124 pushes, 103 cons, 25 copyD, 22 copyH, 10 copyA, 745 increments, and two readers. Exact source signatures and all 8278 target/duration vectors are checked. Small-input regressions are supplementary evidence, not the proof of the variable-input bounds above. The audit also replays the complete 128704-step literal blank prefix and checks candidate4 on two different carried stacks; the receipt uses head-relative coordinates, whereas the replay uses absolute initial-head coordinates.

A complete AX invocation contains the 1031 emitter blocks plus fetch, selector, guard and return. MP has one reader, two pushes on its successful branch, two copies, one cons and a comparison, in addition to fetch/return. Shift has fetch, drain, guard and one reader. Partitioning the finite residual rows into those stated blocks gives fewer than 2048 blocks on every command branch. No loop that chooses the next candidate is included inside a block.

For Y>=2^16 the sum of an already accumulated clock at most Y and F(Y), as well as every new register, is at most Y^16. Hence one entire command, including all temporary values and its contribution to the global source clock, is bounded by

    Y -> Y^D,             D=16^2048=2^8192.

The same bound handles the initial partial AX invocation starting directly at site50. These enormous numbers are fixed constants of the proof; D does not depend on a candidate, proof length, term depth or cut rank.

## 4. Candidate arrival with the persistent store

Fix a candidate N>=33 and start at the actual site50 configuration [4,0,0,0,0,0,0,0,0]. Count the initial partial AX and every command through the end of candidate N, stopping if a halt occurs earlier. The descending-pointer proof bounds this count by

    Q(N)=(N+2)^2.

Take A=N+2^16. Every initial register and the zero source clock are below A. Iterating the preceding command bound gives A^(D^Q) as a simultaneous bound for every command-boundary register, every intermediate register and total source instructions. Since log2(A)<=N+17 and D^Q=2^(8192 Q), the explicit term

    U(N)=2^((N+17) * 2^(8192 (N+2)^2))

bounds the entire source run through candidate N, with all nine registers included. The required initial store is generated by the initial AX and is already counted; it is not assumed to be a small canonical post-AX store.

This iteration is elementary: it iterates a fixed power, not the map Y->2^Y. There is no variable-height tower. For a formal bounded-induction proof use the bound U(N) for the coded list of at most Q(N) block summaries and for all primitive traces. At an intermediate command j the stronger bound A^(D^j) is an EFA term, with D^j=2^(8192j); its successor calculation is arithmetic. A complete primitive source trace of length U on nine registers below U can be encoded below 2^(c(U+1)^2) for a fixed c. Exponentiation in EFA supplies that code and bounded induction proves the local invariants and loop termination.

## 5. Every physical spare and gap is paid for

The checked blank prefix takes 128704 steps and reaches frame F(50,13,V0), where V0 has first nine physical entries [0,0,0,0,0,0,4,0,0] and 57 trailing ones. Each source increment appends one spare 1; each positive decrement increases the tape gap by one. Neither is discarded.

After s source instructions, with all logical registers <=U and s<=U:

    gap <=13+U;
    length(V)<=66+U;
    sum(V)<=9U+57+U=10U+57.

The arbitrary-file runtime contract for every branch has duration

    a*gap+b+c*length(V)+d*sum(V)+sum_{j<9} e_j V[j].

Reading all 8278 exact vectors gives coefficient maxima

    (a,b,c,d,e0,...,e8)=(8,652,4,2,4,4,4,4,4,4,4,4,0).

Thus every source instruction costs at most 68U+1134, and in particular at most 2048(U+1) literal binary moves. The first estimate harmlessly allows nine e_j terms instead of eight. The exact CH contract is positive too. It follows that the entire literal run through candidate N, or an earlier halt, has length at most

    T(N)=128704+2048 U(N)(U(N)+1).

This controls the whole persistent physical file and elapsed time. It does not treat register magnitude as its binary bitlength, ignore the appended spares, or reuse Q105611's reset invariant.

## 6. From a raw refutation to an explicit candidate and history

The existing compiler's largest leaf word is SelectBridge, of length 24+1+21*23=508. Select_i is no larger; a modus-ponens node adds two PUSH words of length22 and MPSuffix of length26, hence70. A proof list bounded by p unrolls to at most 2^(p+2) nodes. The universally halting word AX(0,0,0);compile(p);Shift therefore has length at most

    L(p)=512 * 2^(p+2).

Every field is bounded by p+2 or a fixed literal constant. If a current continuation and fields are below Z>=2^16(p+2), each next command's encoding, using at most three Cantor pairs and a final successor, is below Z^32. Consequently the actual fresh candidate N=Enc(word,0)-1 is bounded by

    N <= 2^((p+18) * 2^(5 L(p))).

The existing exact compiler proves N>=33 and the encoded word halts from every incoming store. Execute the actual search through N. An earlier halt is already sufficient; otherwise the exact word yields a halt on arrival. Sections 4-5 supply the same uniform bound in both cases. To internalize the existing structural compiler argument, attach a finite call/return annotation to the generated command word and its actual bounded execution. Each executed recursive call records its actual input/output store and the two child intervals; an early halt propagates through the remaining ancestors. There are at most 2^(p+2) syntax nodes and at most L(p) command positions. All actual states are bounded by U(N), so this finite annotation has an elementary code bound. Bounded induction in postorder proves the leaf and MP contracts for these actual records. It need not induct on the unbounded formula asserting a contract for every natural input store. This is how the all-store external compiler proof is consumed within EFA, after the explicit execution bounds have been supplied.

Define FH303 concretely, to avoid an implicit compressed witness: for duration t print 1^ell 0 bin_ell(t+1), where ell=floor(log2(t+1))+1, then t+1 complete rows. Each row prints the 2t+1 tape bits on [-t,t], the one-hot head vector of length 2t+1, and nine control bits, in that order. Row width is 4t+11. Intermediate controls are <303 and the terminal is303. Initial and every adjacent literal row are checked. Encode a word w as 2^|w|+value_2(w). The entire history code is below

    2^(20(t+2)^2).

Substituting the displayed elementary bound for N into T(N) and then this final exponential remains a fixed finite expression in +,*,binary power. EFA supplies every full written row. The final witness is not a circuit or abbreviated run. Other ordinary explicit list/rectangle codecs have elementary recodings in EFA.

## 7. Reverse extraction is elementary as well

Given an alleged literal history with t transitions, compare it against the fixed startup. A shorter terminal prefix contradicts the checked successful startup. Thereafter expand up to t+1 source instructions, stopping if CH occurs. Every source instruction has positive physical duration. During this expansion each of the nine registers is at most t+5, the gap at most t+14, and at most t+1 new spares exist, because each primitive source instruction changes a register by at most one. The same affine runtime vectors therefore bound the compared physical expansion by a fixed polynomial in t. Determinism of the literal rows ensures that an alleged terminal history forces CH within that expansion.

Track the abstract command boundaries and annotate every carried top and stack entry with its raw proof. An AX adds only the fixed 21 stored nodes and its top; a successful MP adds one reference node, and a Shift moves existing annotations. All these annotations can be kept as a list of nodes referring backwards. Retain an explicit shadow stack of annotation references whose numerical folding is the actual w. Do not infer its length from w: pair(0,0)=0 may represent several saved zeros. A push extends this explicit list; a pop takes its known head/tail, or uses the zero derivation at the empty bottom. The pair-decode identity validates every case, including those zero aliases. Its length grows by at most 21 per AX and one per successful MP, hence is O(t+1). The number of source commands is <=t+1, so the annotation list has O(t+1) nodes, with raw register labels at most t+5 at the corresponding source times. A final Shift halt has t_top+h=1, selecting an actual stored proof of target1. If a tree derivation is desired, unfolding that reference list costs at most one exponential in t, with ordinary elementary numeral packing. This produces RawRef(q) with an elementary bound in the supplied history code. No consistency or truth premise is used.

## 8. What the circuit method does and does not add

Q105611 has a complete reset to a canonical row A(k). That lets its row circuit form A(k) directly from the bits of k and simulate one short phase. EFA303's boundary includes the whole preceding store, all appended spares and the growing gap. Candidate index k alone does not give that row by the Q construction. I have not assumed a small circuit for those accumulated values.

For every fixed table, EFA can flatten a supplied valid generic segmented diagram: T<=K*S, allocate a prefix-sum list and all rows within a fixed exponential bound in K,S,W, evaluate the finite circuits at each indexed coordinate, and identify equal boundary rows. The converse builds row-selection circuits from a supplied literal history. This is independent of the particular enumerator. Thus circuits cannot bypass the ordinary proof-transport obligation in EFA. For EFA303 they are unnecessary for the execution direction: the direct persistent-store bound above already supplies a full history.

## 9. Remaining mathematical obligation

The accepted external EFA1 equivalence uses one ultrafilter/Boolean quotient model in the ordinary-to-raw direction and finite bounded graph definitions in the reverse direction. It is not an EFA-internal transport theorem. The current source analysis removes the previous scheduler-growth concern at the paper level. It does not remove the unrestricted first-order cut issue or certify the missing finite ordinary proof-template library for the other direction.

In particular no result here identifies raw consistency with Herbrand consistency, changes ordinary Con(EFA1), establishes that the ordinary transport is impossible, or upgrades the whole 303-state calibration to an independently accepted EFA theorem. See LOGICAL-BOUNDARY.md for the precise remaining lemma.
