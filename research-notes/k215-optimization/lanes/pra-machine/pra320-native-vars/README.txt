PRA320 research candidate

machine.tm is a literal binary Turing machine with320 working states,640
transitions, start0, blank0, moves L/R, and halt320.
SHA256 4a58413e99aa0b099022d5d4fc0657f2bf893a3befefd43152e793d053b281c2.

It uses the same twelve-template ground Horn arithmetic and proof-search driver
as PRA322. The only source change replaces58 variable-push macros with the PA196
backend's native form. Each replacement swaps two consecutive increments of
distinct registers. The complete CFG check verifies that all other effects and
successors agree and that the second increment has no other predecessor.
Thus the two increments commute for every natural register valuation.

The source DAG still has239 nodes, but the allocator retains50 old decoder roles
instead of40. The runtime therefore uses268 states instead of271. The former
free initializer transition is now used by the runtime, so initialization adds52
states instead of51. The full literal saving is two states:322 to320.

Evidence in this folder:
 prefix.json: all3945 internal decoder prefixes preserve tape and bind exactly.
 runtime64.json: all5115 symbolic primitive interfaces pass; box rows match.
 initializer.json: exact2712-step blank-to-canonical frame, with gap64.
 audit.json:640 rows, native/dense correspondence, hashes, full initialization,
 and rejection of a deliberately reversed final return direction.

The known CC2 suffix10101 correction is retained: native301/1 enters helper10
instead of16. The initial allocation failed precisely those two CC2 interfaces;
its repaired table and the complete initialized table pass every interface.
The initializer leaves every repaired runtime transition unchanged.

The intended theorem remains halting iff ordinary PRA has a finite refutation.
The PRA presentation comparison is a written mathematical argument, and the
runtime evidence is executable Python checking. No new Lean/Rocq/MM0 kernel
certificate is claimed. The full notes are ../../../research/pra-machine.txt.
The frozen PRA322 and PRA364 candidates remain unchanged.

Parent-directory scripts: native_var_pushes.py, repair_native_vars.py,
pack_native_vars_initializer.py, check_pra320_prefix.py,
check_pra_complete_runtime64.py, audit_pra320.py.
