# Independent resource review: exact EFA303

Date: 27 November 2026. Status: accepted at conventional paper-proof level for the raw-calculus/full-history comparison. The unrestricted ordinary-EFA comparison is not accepted or inferred here.

## Exact result

Let C(p) be the raw proof predicate in the pinned PREDICATES.md and H(h) its complete written-history predicate for the 303-state table. The resource argument supplies an EFA1-formalizable proof of both implications

    C(p) -> exists h H(h),
    H(h) -> exists q C(q).

It supplies elementary bounds for the witnesses and the finite proof-producing operations. It does not prove internally that C-refutability is equivalent to ordinary EFA1-refutability. The current EFA1 proof language has binary power, all bounded induction instances with parameters, and unrestricted first-order intermediate formulas. No Herbrand consistency predicate is substituted.

Primary reviewed source: RESOURCE-BOUND.md, SHA256 564ce42de04cca189bd65d62fbcc8b2b2f9db9ab5990d99abbcc65ae8a923014. Exact table: 9f41472f17b4954da3750a1e027c2143e9a93ccb01280dd8d6974ff7b27f8571. Source sites: f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc. Runtime vectors: 19c3f6a9781cf9639e91bcaee66955f8a8d7734092b8982ab9f22903c8b2e1fb.

The independent snapshot pins the remaining files. The original 24-file packet was copied, hash-checked and left unchanged. Its resource audit was run only in source-copy and reproduced the frozen receipt exactly.

## Macro growth is polynomial in current register values

I resolved the primitive source branches independently from their source-tree paths and checked the emitter partition. The 1031 contiguous blocks contain 124 pushes, 103 cons operations, 25 copyD, 22 copyH, 10 copyA, 745 increments and two readers.

A copy drains and restores a counter, with at most 7Y+2 steps and values at most 2Y. The reader decrements its original input on each outer turn. Its two triangular counters never exceed Y+1, and each inner transfer drains an existing counter. The proposed quadratic time bound is conservative.

For push, after draining the old top and stack, the triangular work counter is at most 2Y. Each outer pass reduces that counter by one; its inner transfer has at most 2Y iterations. Its accumulator is bounded by the displayed quadratic. For cons, first apply the total decoder, retain the saved component, run the same triangular construction and perform the fourfold output transfer. The proposed 512(Y+1)^2 bound covers these operations. The reference block signatures are the actual current emitter, not the positions of the older PA reference program.

Fetch, selector, AX guard, MP comparison and Shift contain only the specified fixed collection of readers, copies, drains and comparisons. The residual source does not contain a further candidate loop hidden in one command. F(Y)=2^16(Y+1)^4 covers these blocks with their entry scratch invariants; those invariants are outputs of the previous semantic block contract.

For Y>=2^16, Y+F(Y)<=Y^16. Include the accumulated source clock in Y, so this inequality pays both work and register growth. Fewer than 2048 such blocks per command gives the fixed exponent D=16^2048=2^8192. This is repeated powering by one fixed exponent. It is not iteration of Y -> 2^Y.

## Scheduler and encoding bounds

At a positive continuation l, the next pointer is at most l-1. A fresh candidate n therefore performs at most n+1 commands, independently of its carried store. Including the initial partial AX at source site50, Q(N)=(N+2)^2 is a conservative count through candidate N.

Starting with A=N+2^16, the recurrence is bounded by A^(D^Q). Its stated majorant

    U(N)=2^((N+17)*2^(8192(N+2)^2))

bounds all nine logical registers, all temporary register values and the total source-instruction count through that candidate or an earlier halt. No post-AX stack is assumed small or reset.

The raw flat proof has at most p lines and fields at most p. Its binary MP references unroll to at most 2^(p+2) tree nodes. The largest leaf word has length 508 and each MP introduces 70 extra commands, so L(p)=512*2^(p+2) is safe. Encoding each command performs at most three Cantor pairs and a successor, covered by Z -> Z^32 with initial Z=2^16(p+2). Thus the stated bound

    N(p)<=2^((p+18)*2^(5L(p)))

is elementary. The actual universally halting word has a candidate at least33, so the search beginning with counter4 does not skip it. Increasing N to the displayed bound preserves all monotone run estimates.

## Physical growth and exact table binding

The retained runtime contract concerns the entire physical file. After s source steps, with source values and s bounded by U:

    gap <=13+U,
    file length <=66+U,
    file sum <=10U+57.

Every increment appends one spare 1. Every positive decrement grows the gap by one. None of these is discarded.

Independent substitution into all thirteen coefficient maxima gives 64U+1134, using the eight nonzero individual-register coefficients. The author's 68U+1134 simply pays an extra register coefficient. Both lie below 2048(U+1). Consequently

    T(N)=128704+2048 U(N)(U(N)+1)

bounds the literal binary runtime, including the actual startup. All 606 dense/native read cases agree under the pinned relabeling. The initial 128704-step full-tape replay, including all 133 nonzero cells, reproduces the source-copy receipt. Those finite checks bind the inputs; they are not the proof of the universal runtime estimate.

The prior arbitrary-file local runtime proof is consumed with its exact frame, positive durations and current 8278 contracts. It preserves all scratch and spare cells and accounts for the halt instruction separately. Its paper-review status is retained; this audit does not turn a symbolic receipt into a Lean theorem.

## EFA internalization and full written rows

For command j, the stronger invariant A^(2^(8192j)) is an EFA1 term. Bounded induction over the supplied command bound proves the growth estimate. Source traces and local loop traces have fixed exponential coding bounds in U. EFA1's total binary power supplies these codes; there is no need for superexponentiation with variable tower height.

The compiled proof is consumed using finite call/return annotations on its actual bounded execution. Its inputs, output stores, child intervals and early-halt flags are bounded in advance. Postorder bounded induction proves the leaf and MP contracts for these records. It does not induct on an unbounded assertion that a subprogram works for every natural input store.

The history contains t+1 complete rows, each with 2t+1 tape bits, the same number of one-hot head bits and nine control bits. Its exact code is below 2^(20(t+2)^2). Substitution of N(p), then T, then this history bound yields a fixed-height elementary expression in p. Every row is physically written in the witness. No circuit, sparse run or abbreviated memory is used.

## Reverse extraction and the zero-pair alias

From a supplied terminal history, deterministic comparison with the fixed initializer rules out an earlier halt. Thereafter compare successive positive-duration source contracts. At most t+1 source instructions can be needed to force CH; a terminal row cannot truncate a successful local contract. Registers are bounded by t+5, the gap by t+14 and added spares by t+1. Polynomial-size physical comparisons suffice.

At command boundaries retain proofs for the current top and h, and an explicit shadow list of proof references whose numerical fold is w. AX adds nineteen actual axiom instances, dummy2 and the old top, and gives either zero or bridge7324 as the new top. Successful MP adds the literal MP node; failed MP supplies zero. Shift moves existing references.

A numerical stack value of0 does not determine its list length: pair(0,0)=0 may retain arbitrarily many saved zeros. The shadow list is essential. Popping a nonempty known list uses the pair identity, including zero aliases; popping an empty list uses the real zero derivation. Thus annotation growth is linear in the number of command boundaries, rather than inferred from w. At a final Shift, top+h=1 selects an existing proof of1.

The reference list, its parameter labels and its flat encoding have an elementary bound in the supplied history. If a tree is requested, one additional exponential unrolls it. Neither direction assumes consistency or truth of the raw calculus.

## Independent executable evidence and limitations

check_resource_independent.py independently verifies the 606 native/dense rows, 8278 runtime target/vector records, exact emitter signatures, 2312 macro arithmetic cases and 6015 shadow-stack alias cases. The affine substitution is recomputed independently. The author audit is reproduced separately in source-copy.

The first version of my alias-test helper decoded Cantor numbers by a linear search. Iterated pairing made that test unnecessarily slow; I stopped it and replaced only that test helper by the exact integer-square-root inverse. The current checks pass. No production source, table or proof note was changed.

This is a source-level EFA-formalizability result tied to exact inputs. It is not a kernel-checked arithmetic proof. The logical gap remains the ordinary/raw proof transport: the forward unrestricted ordinary direction and the complete reverse finite graph/proof-template library must still be supplied. The scheduler and literal-history resources themselves no longer constitute an open obstruction for this table.
