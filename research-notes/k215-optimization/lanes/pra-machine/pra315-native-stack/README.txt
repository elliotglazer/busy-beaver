PRA315 research candidate

machine.tm has315 working states,630 transitions, start0, blank0, movesL/R,
and halt315. It combines263 runtime states with52 initializer states.
SHA256 f10c269a4f9f84b74c0ec2e207861df3f6b6b31be2c5856653afbf3b9af88e7a.

This keeps PRA320's twelve-template arithmetic, numerical syntax, axiom formulas,
and proof-search commands. It changes only the source shapes implementing stack
and proof-list unpairing, binary constructors, and a block of four increments.
The native forms share more decoder states with the PA196 runtime.

Every replacement has exactly the same full control-flow graph. Four replacement
contexts would create a failing six-zero decrement suffix. Each receives a
no-op prefix (CB1,CB1); its second leaf is unreachable. The complete source
check proves equivalence after skipping only these inserted identity controls.
The left-bit CB1 action is(0,L,4). It has no old allocator donor, so the inherited
donor filter reports PREFIX_FAIL. This is not treated as a runtime proof.
The exact prefix binding and complete symbolic runtime are checked separately.
All5123 interfaces pass, including the inserted controls. The known CC2 entry
correction301/1 to(0,L,10) remains necessary and is retained explicitly.

Evidence in this folder:
 prefix.json: all3953 internal decoder prefixes preserve tape and bind exactly.
 runtime64.json: all5123 symbolic interfaces pass; native box rows match.
 initializer.json: exact2712-step blank-to-canonical frame, gap64.
 audit.json:630 rows, native/dense correspondence, hashes, exact initialization,
 and rejection of a deliberately reversed final return direction.

The intended theorem is halting iff ordinary PRA has a finite refutation.
The arithmetic comparison remains a written mathematical argument. The Python
symbolic checker is not a new Lean/Rocq/MM0 kernel certificate. PRA320 and all
previous accepted research candidates are unchanged.

Source: ../pra-pa-padded-native.sites.json
SHA25649a7ebd29f55a0cb9ad1ddc931dc5620a4a1abfb565919b5c06ef9b41da43af6.
Research: ../../../research/pra-machine.txt, section14.
Scripts: normalize_native_padded.py, allocate_pa_cb0_candidate.py,
repair_padded_native.py, pack_padded_initializer.py, check_pra315_prefix.py,
check_pra_complete_runtime64.py, audit_pra315.py.
