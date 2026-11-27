# EFA1988: ordinary EFA consistency and literal histories

This packet gives an actual blank-tape, two-symbol deterministic Turing machine with **1,988 working states**, start state 0 and terminal state 1988. Its table is `efa1988.tm` (SHA256 `8f899eca81c37f4aa19b1ce0005173cc4b54f8686ed4bb47ce747c204d2526df`). Each line is `state read write direction next`; there are 3,976 lines. Halting is arrival in the terminal state, which has no outgoing rows.

The paper proves in the frozen binary-power presentation EFA1 that this machine does not halt exactly when ordinary EFA1 is consistent. Ordinary proofs are unrestricted first-order proof lists. The machine histories contain every literal tape configuration, head position and control; no compressed history predicate is used. The proof is a written argument with finite replay evidence, not a Lean formalization.

Read `efa1988-complete.pdf` for the full proof. Part I reproduces the original 15-page EFA9840 source calculus and both elementary proof conversions, including the 61-clause appendix. Part II defines the final machine, proves the pooled implementation and the new startup, and gives EFA-internal forward and reverse full-history bounds. The historical physical machine in Part I does not define the final machine.

## Reproduce

With Node 24, from this directory:

```
node experiment.mjs
node verify-semantics.mjs
node independent.mjs
node verify-corruptions.mjs
```

No external packages or network calls are needed. The fixed build tests the two partial-fold orders at dense-printer width eight and selects 1,988 rather than 2,008. `receipt.json` records its constants and table hash; `map.json` is its row-projection certificate. The independent checker walks all 94,303,117 startup transitions against the literal table, then separately reconstructs 36,864 instruction-entry windows, 260 feasible returns and 816 core windows. The independently produced mask has SHA256 `8b0696f14309d10364844d554f91072276ffbabc6ebc7ebeb69644b5f37e084f`. There are 4,054 covered raw rows, all 1,988 final working images, and one covered halt row. First-row write, direction and next-control corruptions are rejected.

The semantic checker exercises all 61 records, 4,422 primitive operations, 366 whole-record cases, 732 rejection controls, 180 pool restorations, 24 field parses, 30 reset/cursor tests and all ten ordinary-EFA fixtures. These finite tests accompany the arbitrary-size invariants in the paper; they do not replace them.

To rebuild the PDFs with Tectonic and its cached TeX bundle:

```
tectonic efa1988.tex
tectonic efa1988-complete.tex
```

The complete volume uses the included original `ordinary-proof/efa9840.pdf` unchanged. `qa_pdf.py` checks the embedded text and renders the new pages using the documented local bundled tools.

## Changes and limits

Relative to frozen EFA2120, a shared splice opcode with unary distance, retained old parameter fields, deferred cursor clearing and eight fixed literal phrases first gave EFA2049. Its mathematical review is included unchanged. The final reduction replaces only the fixed blank initializer, yielding EFA1988. It prints dense ROM bits and expands them before entering the same 144-instruction, eleven-stack VM. This trades a larger fixed startup time for 61 fewer states.

The ordinary source, its consistency predicate and its proof transforms are unchanged. The historical EFA303 compact Horn calibration remains unresolved internally and is not used. No minimality claim is made. `research/` retains the bounded search and intermediate findings; the copied Z loader note is a donor explanation, with Z-specific counts, not an EFA binding. Use the EFA manuscript and receipts for EFA constants.