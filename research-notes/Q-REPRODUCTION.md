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
