# Q research fixtures

These checks exercise reference compilers and proof verifiers. They do not prove the open polynomial blank-search coverage assertion or provide a new literal two-symbol machine.

The sibling directory layout is preserved, including the unchanged 25,573-bit QIL program and its ordinary-Q checker. With Python 3, from the repository root run:

```sh
python research-notes/q218-baseline-20261127/dominant_syntax.py
python research-notes/q183-20261127/object_chart_checks.py
python research-notes/q183-20261127/axiom_corpus_checks.py
python research-notes/q183-20261127/label_collapse_checks.py
python research-notes/q183-20261127/solution_fragment.py
```

The construction agent reported the dominant-codec run passing 65,536 raw-decoder comparisons, 65,536 pair cases, 262,144 constructor cases and 65,536 raw-freshness cases. A 128-deep test chain used 2,864 bits. Its source hash is fa0b7486bfd457857191b7affca679c3ed3c9e4d802497a6887af95d8f3290f5.

The chart agent reported its theorem-prefix fixtures accepted by the unchanged QIL interpreter and their False-terminal forms rejected. These are finite interface tests, not proofs of refutation coverage. The source-specific mathematical assumptions and independent reviews are in q218-review-20261127. The metadata records the source bytes archived here; the release coordinator reran all five commands from the publication checkout successfully; see evidence/fresh-checkout-audit.json for outputs and timings.

## Added proof-library and live-interface checks

The November 27 proof-calculus snapshot adds the following commands. They test finite implementations and rule certificates; none establishes the open whole-refutation blank-search bound.

```sh
node research-notes/q218-baseline-20261127/replay_library.js research-notes/k215-optimization/lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json research-notes/k215-optimization/lanes/k-schema/viable-alternative/native-universal-instance-certificate.json
python research-notes/q218-interface-20261127/general_ui_checks.py
python research-notes/q218-interface-20261127/closed_ui_checks.py
python research-notes/q218-interface-20261127/independent-review/root_occurrence_v1.py
```

The independent occurrence checker uses an immutable graph and original Horn clauses instead of the implementation's replay matcher. Its six negative controls target stale pointers, mistaken identity and fact rebinding. See the [current status](Q-CURRENT-RESULT.md) for mathematical qualifications and the separate search obligations.

The following additional checks reproduce the theorem-bank repair and independently test lexical proof normalization:

```sh
python research-notes/q218-interface-20261127/theorem_bank_checks.py
python research-notes/q218-review-20261127/check_normalizer_independent.py
python research-notes/q218-review-20261127/check_bank_cycle_independent.py
python research-notes/q218-review-20261127/check_bank_cycle_independent.py --rejected-source
python archive-tools/verify-q-snapshot.py
```

The last cycle command deliberately loads the preserved rejected implementation and must reproduce its spurious eight-row False certificate; the default command must reject the same cyclic input in the corrected implementation. Neither output is an ordinary Q refutation. The fixture violates the acyclic dictionary contract. See [the findings ledger](Q-FINDINGS-20261127.md).


## Post-v6 clause and shallow-substitution checks

These five commands were rerun from the publication copy. The independent shallow checker also loads the pinned historical ordinary verifier; its limits are explicit test resources, not logical restrictions on the theorem.

    python research-notes/q218-review-20261127/check_clauses_independent.py
    python research-notes/q218-review-20261127/check_elimination_models_independent.py
    python research-notes/q218-review-20261127/check_horn_backdoor_independent.py
    python research-notes/q218-review-20261127/check_shallow_normalizer_independent.py
    python research-notes/q218-interface-20261127/shallow_ui_normal_checks.py

[Recorded outputs](../evidence/q-post-v6-checks.json) accompany the two supplemental frozen manifests. Corpus coverage, complete blank search and a qualifying literal 218-state table remain open.

## Witnessed-reverse and modal milestone

The source-level witnessed-reverse theorem has no executable selector to run yet. Its exact source and independent review are pinned in CALIBRATION-PRINCIPAL-SNAPSHOT.json. The finite supplied-domain checks can be rerun with Python -B on research-notes/q218-review-20261127/check_principal_shells_independent.py and check_modal_independent.py. These validate their respective conditional constructions, not a complete Q machine. See evidence/q-witness-modal-checks.json for publication-copy results.
