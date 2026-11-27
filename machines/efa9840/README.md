# Direct ordinary-EFA machine

The main result is a 9,840-state blank-tape, two-symbol machine with an author paper proof of

    EFA ⊢ Nonhalt(M) ↔ Con(EFA1).

EFA1 is the archived ordinary binary-power EFA presentation, with unrestricted first-order proofs and all bounded-induction instances. `efa9840.pdf` contains the argument and all 61 clauses. The machine uses literal flat tape histories, not accelerated traces. This bundle is ready for parent artifact review; it is not a Lean development.

Table: `rom/ordinary-rom.tm` (start 0; working states 0–9839; halt 9840; two-way all-zero tape; head initially 0).
SHA256: `73badcc9e8093869eaa094af2d407bf9d4bc72a5876e8ff3f9f2ba97522d8f47`.

From this directory, with Python 3.12 and Node 24:

```text
python export_rom.py
node rom/build.mjs
python fixtures.py
node rom/verify-semantics.mjs
node rom/verify-mutations.mjs
python export_clauses.py
tectonic --keep-logs efa9840.tex
```

The uncompressed table is the claimed result. `ordinary-packed.tm` is a larger, separately checked intermediate. The generator uses only Python/Node standard libraries; Tectonic may fetch standard TeX packages/fonts for the paper. The local run used Python 3.12.14 and Node 24.22.3.

Expected uncompressed checks: 61 clauses; 13 stacks; 188 VM instructions; 10,937 ROM bits; 2,139 four-symbol controls; 8,755 binary body controls before quotient; 8,016 after quotient; 1,824 initialization controls; block width 16. All 9,840 controls are graph reachable. Checks cover 940 stack examples, all 34,224 binary neighborhood cases, every quotient row, and the full 1,946,757-step blank startup. There are ten accepted semantic fixtures, each with wrong-goal and truncated-script rejection, two bounded-syntax rejections, a ROM mutation rejection and five physical-compiler mutations.

For the separate historical baseline:

```text
python verify_baseline.py
```

This confirms EFA303's table, native/dense renaming, state bisimulation and full startup. It does not close the historical construction's EFA-internal proof-transport gap.

`PROJECT.md`, `INVENTORY.md`, `FINDINGS.md`, `RESEARCH_LOG.md` and `INTERNAL_TRANSPORT.md` retain scope, evidence and unresolved findings. `SHA256SUMS.json` covers source, tables, proof documents, logs and historical evidence. Disposable Python caches and rendered PDF-preview PNGs are excluded; `pdf-check/QA.md` records the visual review. Do not re-run `tighten_paper.py`: it is retained as a historical editing script, not a reproducibility command.