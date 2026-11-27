# Folding the two fixed-point tests in ordinary NF

The nine-row ordinary calculus and the chronological postfix instructions are specified by NumericalLogic.lean, NumericalAxioms.lean, NumericalEmitterBatch.lean and NumericalEmitter.lean in NF_AxCount_194/lean/upstream. NumericalCodes.lean proves that s has code 1, while B and goal each have code 3. The latter two occur in different syntactic roles.

Replace rows 1 and 7 by one row selected by register 3 (the current c). For c=0 emit row1(a,b). For c>0 emit row7(a,b). All remaining families keep every old substitution u<=a. The union of generated axioms agrees exactly in both directions. To recover row1 or row7 use respectively c=0 or c=1 and u=0. Induction on the ordinary derivation, preserving MP, gives equality of the entire deductive closures. In a search with a dropped final stack entry, put this tester in the interior and leave an independent two-variable K row last, so that the original missing-last-row recovery strategy can be reused. This placement still needs integration with the ordinary NF192 command-word proof.

A single register conditional suffices. Abbreviate push4 by A, push5 by D, push0 by Z, incTop by P, application/equality by X (identical numerical constructor), and implication by I. Execute

    A D X D X Z P
    .seq (.dec 3) (.seq (.inc 3) [ P P I Z P P P ])
    Z A X D X X I

The brackets expand as the ordinary sequential composition of the listed macros. At the guard, the last two stack items are E=(a b=b) and 1 on top. A zero decrement returns br 1, consumed by the outer seq, which skips the insertion. A successful decrement is restored immediately. The insertion changes E,1 into (E implies goal),3. In both cases the suffix constructs ((q a) b), forms the appropriate oriented equality and adds the outer implication. Every other register and older stack element has the stated original behavior; both branches generate exactly one formula.

The previous two rows have 14 and 21 postfix macros (35 total). The replacement uses 21 postfix macro sites plus two primitive counter instructions. Counting expanded inc/dec/br/cont leaves of the exact existing macro Code blocks, push4/push5 cost 26 each, push0 costs 19, incTop costs 1, implication costs 25, application/equality costs 26. Thus the former rows cost 324+373=697 leaf occurrences versus 375 now. These are syntax-tree leaf counts. The physical compiler can identify continuations, thread branches and repack addresses, so this has no certified literal-state saving.

## Ordinary NF192 command-word proof

The ordinary NF192 dispatcher retains the last two row values in top and cache (ProofCommands.lean, afterAX). ProofWords.lean, extract_rows, retrieves every row of a list of length at least two while preserving the old top and entire stack. Thus the last-K placement is optional here. The earlier caution concerning a dropped final entry applies to later Counting dispatchers.

For eight-row batches, change resetWord to AX(0,0,0,[]) then six NIPs then MP(0); change recoverWord to the same AX then seven NIPs then SWAP. The reverse blank batch has head z, second y, and a six-element tail F. After AX the state is (z, F ++ oldTop :: oldStack, y, 0). Six NIPs discard F; MP(0) produces zero top and cache regardless of the comparison. Seven NIPs instead put oldTop in cache; SWAP restores the incoming top and stack with parameter zero. This proves the two uniform reset/recovery properties used by builds_mp.

From reset, choosing AX(u,b,a-u,replicate c (0,0)) realizes the desired eight-row batch for any u<=a and all c. Every retained row is therefore buildable by extract_rows; for the tester choose c=0 or c=1. Soundness is unchanged because every emitted instance is an original axiom. Modus ponens uses the same minor/major concatenation, NIP, SWAP, MP(b), and revised recoverWord. The detection proof then uses the same cache-goal comparison. Hence the changed abstract search has exactly the original buildable conclusions.

The exterior graph check in fused_source.py compares every one of the 161 exterior decoded instructions with the relocated NF192 instruction, including both decrement targets and the special halt flag. No outer jump enters the interior of the changed batch except through the entry at 40.
