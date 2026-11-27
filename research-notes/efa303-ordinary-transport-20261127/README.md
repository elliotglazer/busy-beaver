# EFA303 ordinary-transport stress-test checkpoint

This additive checkpoint isolates a numerical-evaluation obstruction using actual ordinary EFA1 proofs. It is not a solution or impossibility proof for the ordinary-to-raw refutation implication.

Read ATTEMPTS.md for the exact ten-line proof family, the distinction between numerical values and short witness terms, and the precise remaining lemma [OC]. The syntax source and PRA adapter are copied under inputs/ with exact hashes in the manifest.

To reproduce in a writable copy, run:

    python witness_family.py

The executable writes a deterministic receipt and the exact depth7 proof payload. It checks all used frozen EFA1 constructors, parses the encoded proof back into syntax, tests68 tower depths through512, and rejects18 corrupted proof/payload examples. It never evaluates a variable-height tower.

The family uses only reflexivity, K, S, instantiation, MP and generalization. Its final formula is an ordinary existential theorem, not a refutation. Its short witness term is already visible. The obstruction applies only to uniform numerical evaluation or unrestricted numerical witness extraction; it is not evidence of an unavoidable blowup in an evaluation-free proof translation.

The exact EFA303 resource checkpoint and accepted independent review are separately pinned in ATTEMPTS.md. All previous frozen files are unchanged. No Git or publication action was taken.
