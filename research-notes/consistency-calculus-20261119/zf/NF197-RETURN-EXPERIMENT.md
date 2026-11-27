# Transferring the NF197 return deletion to ZF207

The new public Counting197 construction removes a return instruction and changes the proof-word encoding to tolerate the resulting extra stack pop. This suggested a direct experiment on ZF207. The result exposes two distinct obligations: correctness on valid source frames and correctness of the blank initialization. Passing the first does not establish the second.

## Direct deletion

ZF207 has a corresponding return at source ordinal4328, path101011, instruction CC3. Native decoder state17 represents the pair whose left subtree starts at101010 and whose right leaf is that return. State17 has only one incoming transition, native row11/read1, and its read0 transition is0,R,83.

delete_mp_return.py redirects native row11/read1 to83, removes both rows of17, deletes source4328, and shortens every101010 prefix to10101. The resulting literal table has206 working states and412 rows. The source has4,340 instructions.

Table SHA-256: f586d9a3a6fbdb3cfdd36edb7a97227530a1a6328288cb8d3a45a82c3c66afd5.

Source SHA-256: 6dada65ef2b46cef767aaf4434cded2472f9880368bb71944b01d4683edb6f28.

The full symbolic source checker passes all5,643 primitive/branch cases, using arbitrary natural gap and arbitrary valid register file, with8,678 interior decoder entries. It uses the same reviewed M6 symbolic rules as the accepted207 baseline. This verifies the changed source program, not equivalence to the old command semantics.

The literal blank machine nevertheless halts after44,441 transitions. The candidate is therefore rejected. It does not encode the intended ZF inconsistency search. Root independently reproduced this finite halt.

The source reason is that the deletion falls through into the old Shift routine. SearchCommands.lean specifies Shift as testing t+h=1 and then replacing the top with the old cache while popping the next stack value into the cache. After a successful MP, the result is in top and the cache is0. The extra Shift discards the result rather than performing Counting197's top-preserving pop. The published NF proof-word translation cannot simply be copied over.

## Top-preserving pop probe

Changing the return instruction from CC3 to CB1 skips the top/cache transfer at4329..4338 and continues at4339. At the next outer pass, the routine tests the existing cache and pops the stack into the cache while leaving top intact. This is the intended top-preserving pop route on valid command frames.

The physically correct native row is17/read1 =0,L,127. The donor alternatives0,L,10 and0,L,38 fail the complete source contract at4328. nip-return207-0.tm retains207 states and passes all5,644 symbolic primitive/branch cases, including8,678 interior entries. Its blank execution halts after43,227 transitions. It remains an unaccepted cold-start probe, not a consistency machine.

SearchCommands.lean also shows that successful MP already adds a zero to the stack. The top-preserving pop would consume that zero automatically. Failed MP would instead pop the old stack; AX would expose head1 as cache and leave the gate on top. A complete proof-word translation must address failure, AX extraction, generalization, parameters, and the new observation schedule. The existence of provable code0 is confirmed by SearchProvability.proved_zero, but that alone does not settle these obligations or initialize the literal machine correctly.

The current candidate uses every transition row during either the complete symbolic primitive family or the frozen register-box protocol. The box protocol rows match the candidate table exactly. Thus no entire unused transition row is available for a free cold-only repair. A repair may still distinguish cold and valid contexts using an existing helper.

Fresh decoder contexts for this physically correct CB1 variant contain10,771 distinct cases, including363 observed startup entrances and all symbolic interior returns. A120-second pair-fold pass checked98,404 choices without a reduction. A helper-routed pass exhausted132 pairs with one common row and109,298 possible changed actions, also without a reduction. These are bounded negative experiments, not impossibility claims.

Relevant artifacts are mp-fallthrough206-receipt.json, mp-fallthrough206-physical.json, nip-return207-0-receipt.json, nip-return207-0-physical.json, nip-return207-0-unused-valid-rows.json, nip-fold-receipt.json, and nip-helper-fold-receipt.json. All local processes for these experiments terminated. No Lean build, publication, or author contact occurred.
