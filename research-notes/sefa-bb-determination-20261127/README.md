# Can a theory prove a numerical Busy Beaver value?

Fix a theory T, its ordinary proof predicate and its interpretation of arithmetic. For each row below, the question is whether SEFA proves

> T is consistent if and only if there is no number b for which T proves BB(n) = b.

Here BB counts steps until first halt on the blank tape of a binary n-working-state machine. A proof of a particular numerical equality qualifies even if the numeral is incorrect. The statement quantifies over all coded numerals and proof codes inside SEFA. The arguments use ordinary consistency. [Common proof (PDF)](numerical-determination.pdf) · [Definitions and proof (text)](NUMERICAL-DETERMINATION.md)

| Object theory | n | Evidence for the numerical statement |
|---|---:|---|
| SEFA | 322 | The proof specializes the ordinary SEFA322 calibration. Its syntactic proof printer is justified on paper. The implementation replay covers 8,804 cases. [Paper](sefa/SEFA322.pdf) · [Text](sefa/SEFA-ORDINARY-BB322.md) |
| PRA | 235 | A halting history yields an ordinary refutation by printing Horn derivations. The opposite direction used for determination is a fixed PRA proof. [Paper](pra/determination.pdf) · [Peer review](review/pra-peer.md) |
| PA | 184 | A halting history yields an ordinary refutation for the pinned Foundation proof predicate. A fixed PA proof supplies the other direction needed for determination. Full two-way calibration inside SEFA remains open. [Paper](pa/SEFA-PA184.md) · [Peer review](pa-peer/REVERSE-FOUNDATION-REVIEW.md) |
| Zermelo set theory | 1,480 | For ordinary flat Hilbert proofs of Z with Infinity, Foundation and full Separation, the paper obtains the numerical theorem already in EFA. [Paper](z/Z1480-SEFA.pdf) · [Review](review/Z1480.md) |
| ZF | 192 | Chang's literal table, together with the marked-model construction carried out inside ZF, gives the ordinary ZF numerical theorem. [ZF corollary](zfc/ZF192-COROLLARY.md) |
| ZFC | 192 | The same table gives the ordinary ZFC numerical theorem. The object proof uses the constructible universe inside a set model of ZF. The corrected simulation bound includes the independent tape padding. [Paper](zfc/SEFA-ZFC192.pdf) · [Correction](zfc/CORRECTION.md) · [Peer review](review/zfc-peer.md) |
| C₀ | 198 | The paper gives both directions of ordinary calibration for each of two literal tables. The review covers the finite witness argument and the resource bounds, assuming the upstream tape contracts. [Paper](c0/C0-198-SEFA.md) · [Peer review](review/c0-peer.md) |
| NF | 173 | The new supplement extracts an ordinary NF refutation from a literal halt. The fixed internal proof in the converse direction remains open. [Paper](nf/NF173-SEFA.md) · [Halting direction](nf/supplement/NF173-OUTER.md) |
| NF + AxCount | 182 | The finite witness printer handles the counting and marker rows. A new paper argument constructs the marked chart. The author proposes both remaining transfers using a finite basis and native proof-word search. Peer review is in progress. [Chart argument](axcount/chart-and-converse.md) · [Proposed proof](axcount/native-lower.md) [Paper](axcount/paper.md) · [Finite interpretation](axcount/finite-interpretation.md) |
| NF + CS | 197 | A halting history now yields an ordinary refutation on paper. The full v15 manuscript explicitly supplies its theory comparison in PRA. The internal step from nonhalting to consistency of the choiceless NFU theory is under review. [Paper](nfcs/NFCS197-ORDINARY-BB.md) · [Positive direction](nfcs/POSITIVE-BRIDGE.md) · [v15 source check](review/NFCS-v15.md) |

Each result is a mathematical paper argument. No entry here claims a proof-assistant verification of the complete SEFA theorem. The conclusions for PA and PRA concern proofs of numerical values. They can be obtained without proving in SEFA that every ordinary refutation makes the particular machine halt.

## Check the evidence

From the repository root, run

```sh
python -B research-notes/sefa-bb-determination-20261127/review/check_tables.py .
node machines/pa184/verify.cjs
python -B machines/pra235/pra235/check.py
```

The first command checks ten distinct transition tables, including two for C₀. ZF and ZFC use the same file. The check verifies the state and row counts, start and halt controls, and rejects a duplicate row in each file. Its output can be compared to the [recorded hashes and counts](review/table-bindings.json). The [Z replay](z/NOTES.md) checks all 3,022 covered raw transitions, and the [SEFA322 replay receipt](review/sefa322-runtime-replay.json) records the dispatch checks.

[Findings and corrections](FINDINGS.md) · [Scope and definitions](PROJECT.md) · [File hashes](SHA256SUMS.json)

The [original author files](author-originals.zip) retain the submitted bytes of manuscripts and scripts whose relative links or data paths changed during archiving. All other source and paper files retain their submitted bytes.
