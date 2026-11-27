# Ground/source/runtime proof support

Deliverables to retain are the proof `.md` and `.tex`, the portable logical
certificate, its frozen checker and replay wrapper, the three fresh audit
receipts, the endpoint/fold audit scripts, and the complete `proof_dependencies`
directory. The large `inputs` and `recovered` directories are recovery scratch
and are not needed in the final bundle.

The following three replays are self-contained within this directory and use
only Python's standard library:

```text
python replay_logical_certificate.py
python proof_dependencies/target211_correctness/source/check_source_contracts.py
python proof_dependencies/target211_correctness/runtime/kernel_word_certificate.py
```

The first proves the numerical side-condition-compatible propositional basis
by a finite schematic certificate. The second binds the 103 original helper
bodies and their exact source expansion. The third binds all original kernel
rows and 18 local identities to the included word-induction proof. Finite
certificates are not substituted for the unbounded inductions in the documents.

The original helper source has ten families and the old kernel has a different
initializer. Only their specified helper/kernel lemmas are inherited. The new
proof supplies the nine-family C0 quotient calibration, comparison reorder,
source deletion, later kernel transforms, and current blank seed explicitly.

Within the full parent workspace/checkpoint, also run:

```text
python research/ground_agent/audit_exact_endpoint.py
python research/ground_agent/audit_exact_endpoint.py 198
python research/ground_agent/audit_new198_fold.py
```

These scripts pin the relevant literal tables and source files by SHA-256. The
endpoint script independently constructs the entire expected canonical tape;
it does not trust the seed in an old receipt. The new-fold script uses complete
literal predecessor sets and four minimal words, not the searcher's inferred
abstract invariant.

To regenerate the integration fragment, run `python build_tex_fragment.py`
(Pandoc required). The output needs only `amsmath`, `amssymb`, and `hyperref`.

The long historical proofs are supplied in `proof_dependencies` so that each
inherited conventional lemma can be inspected. The current table remains a
mathematical certification, not a newly compiled Lean endpoint.
