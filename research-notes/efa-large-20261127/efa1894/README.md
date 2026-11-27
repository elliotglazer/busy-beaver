# EFA1922

An actual blank-tape deterministic Turing machine with two tape symbols and **1,922 working states**. State 0 starts; state 1922 halts and has no outgoing rows. The 3,844 lines of `efa1922.tm` are `state read write direction next`.

Table SHA256: `e9de5aaa6217c1b21e9153453be2c3ec2ca777e1cb9c03b1700b140bd45fc6bf`.

The paper establishes EFA1-provable equivalence between ordinary EFA1 consistency and nonhalting of this exact machine. EFA1 is the pinned binary-power presentation with unrestricted ordinary first-order proof lists. Its 61-clause source and both ordinary proof conversions are unchanged. Histories contain every tape configuration, a one-hot head marker and twelve control bits. This is a written proof and executable finite replay evidence, not a Lean formalization.

`efa1922-complete.pdf` contains the full original 15-page ordinary-calculus proof, including all 61 clauses, and the complete new implementation proof. The historical state counts and physical machines in Part I do not define the final target; Part II fixes that target and its history encoding.

## Reproduce the final object

With Node 24, no external packages or network access:

```
node build.mjs
node semantic.mjs
node independent.mjs
node verify-corruptions.mjs
```

The fixed build uses six literal phrases, unary splice distances, one parameter pool, retained old fields, a ROM initialization record and dense-printer width 8. It checks both fold orders and selects 1,922 rather than 1,930. `map.json` binds the literal projection. `rule-image.bin`, `coding.json` and `program.json` expose the exact ROM and 121-instruction VM.

The literal checker replays all 106,149,051 startup steps and compares the projected table at each step. It also independently reconstructs 15,488 entry windows, 237 feasible returns and 816 core windows. The 3,925-row mask has SHA256 `cfc354e16288db173b42e58678bea136bfde24bc951da7c23d2bf6849a70b343`; all 1,922 working images occur and one covered row enters halt. A corrupted first write is rejected; three separate header/glue corruptions also fail.

The semantic checker covers all 61 true clause records and 4,422 primitive operations, 366 whole-record tests, 732 malformed/truncated controls, 180 field restorations, 24 parses, 30 reset continuations, 20 explicit initialization/skip tests and all ten ordinary-EFA fixtures. These tests accompany the unbounded invariants in the paper.

To rebuild the documents using Tectonic and its cached TeX bundle:

```
tectonic efa1922.tex
tectonic efa1922-complete.tex
```

The complete volume embeds the included original `ordinary-proof/efa9840.pdf` unchanged. `qa_pdf.py` checks both embedded manuscripts and renders the new pages using the documented bundled local tools.

## What changed

The prior frozen EFA1988 uses a chain of control states to push the 23-bit fixed goal. EFA1922 stores that goal as a 40-bit leading ROM record: the reversed goal's literal pushes, followed by G and E. Trial setup executes it using the existing interpreter. Every subsequent nonempty-goal dispatch skips that record before reading the user's clause selector. It is not a new proof rule and never contributes a node to proof extraction.

This removes 14 VM instructions at corresponding phrase settings. A bounded search also changes the literal phrase count from eight to six. The ordinary 61 clauses, certificate syntax and consistency predicate remain exact. The larger fixed startup and one extra interpreted setup do not change the elementary nature of either witness transformation.

Historical EFA303's compact-calculus internal calibration remains unresolved and is not used. No minimality claim is made. `research/` retains bounded search results and the proof delta; those exploratory scripts preserve their original sibling-path imports, while all final build and replay commands above use only this packet's local files.