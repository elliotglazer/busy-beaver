# Supplementary PRA243 audit

The frozen candidate is ../pra243/MANIFEST.json at d4dd05443ac2e1740bca4d96f813d3ed1e766c9461552aaf55a0a4c249a71a4c. The supplemental calculations here apply to its exact assumptions and are outside that manifest.

ADVERSARIAL.md records the finite-set cut-admissibility, eigenvariable, masking, induction witness, and zero-arity review. The scripts below check additional actual proof objects:

    python -B mask_certificates.py
    python -B horn_adapters.py

The first constructs nine-rule equality proofs at arities 0–8. Its opaque supplied symbols are never unfolded. The arity-zero case uses and discharges an unused variable, and a separate negative control sends illegal one-slot Goodstein to the frozen grammar. No new axiom is installed.

The second script takes four archived symbolic certificates with an earlier twelfth axiom of right identity. It converts every use into an actual eleven-schema proof of right identity. Its exact outputs are the four gzipped JSONs and horn-replay.json. Unpacking a JSON gives a constructor DAG, the entire AX/MP proof array, and the precise assumptions and endpoints. Only the generic Goodstein schema, a proof transformer taking three actual input proofs, has three open premise positions. The other three outputs are premise-free. The source-linked arity-zero and proper-parameter examples verify every claimed source-line conclusion through the nine-rule checker and the four nontrivial tuple-packing goals. The original historical input byte hashes and uncompressed H11 output hashes are in the receipt.

The eleven-schema replay rejects a twelfth axiom in every example. These finite checks exercise the mathematical compiler. They do not supply an unbounded equivalence by testing examples. The independent EFA-lane reviewer has reported a separate replay of all 47,229 rows, with exact premise counts and endpoints. Its full review belongs to its separate directory.
