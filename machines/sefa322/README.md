# SEFA322

This [322-state table](sefa322.tm) is a quotient of [SEFA360](../sefa360/README.md). Both machines have the same blank-tape halting time whenever either halts. The proof search still uses the same 21 schemas. The [ordinary SEFA consistency comparison](../sefa360/TRANSFER.md) is a paper argument. The quotient adds no logical assumption.

The row verifier checked the startup on two tapes and every row used by the 8,804 symbolic cases, including the protected register-file transitions. Each covered action has the same write and movement and the projected next control. The 650 covered rows have 322 working images and a separate halt 322. Replaying the original deterministic run for the duration of any quotient history gives the reverse implication, even when states have several preimages. Nine control bits suffice for both literal histories.

[Row verifier](verify.py) · [Verification receipt](verified.json) · [State map](map322.json)

Run python -B verify.py ../sefa360 ../../research-notes/k215-optimization/lanes from this directory. The table SHA-256 is e1fa8155a2bd34533c2162a2375cdb09dc5e1d2dedebfbc725be91f86a3b75be.
