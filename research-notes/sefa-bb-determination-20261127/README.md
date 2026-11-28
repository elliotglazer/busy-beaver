# Can a theory prove a numerical Busy Beaver value?

The two additions to this edition are [the Q paper](q/Q75239.pdf) and [the EFA paper](efa/EFA1732.pdf).

| Object theory | Metatheory | Working states | Result |
|---|---|---:|---|
| Robinson Q | B = IΔ₀ + Ω₁ | 75,239 | B proves ordinary Con(Q) iff the machine admits no generic segmented halting diagram. A conventional full-history equivalence in B remains open. [Proof and reproduction](q/README.md) |
| EFA | EFA | 1,732 | Ordinary Con(EFA) is equivalent in EFA to full-history nonhalting and to the absence of an EFA proof of any numeral value for BB(1732). [Proof and reproduction](efa/README.md) |

## Numerical determination in SEFA

Fix a theory T, its ordinary proof predicate and its interpretation of arithmetic. For each row below, the question is whether SEFA proves

> T is consistent if and only if there is no number b for which T proves BB(n) = b.

Here BB counts steps until first halt on the blank tape of a binary n-working-state machine. A proof of a particular numerical equality qualifies even if the numeral is incorrect. The statement quantifies over all coded numerals and proof codes inside SEFA. The arguments use ordinary consistency. [Common proof (PDF)](numerical-determination.pdf) · [Definitions and proof (text)](NUMERICAL-DETERMINATION.md)

| Object theory | n | Evidence for the numerical statement |
|---|---:|---|
| SEFA | 322 | The proof specializes the ordinary SEFA322 calibration. Its syntactic proof printer is justified on paper. The implementation replay covers 8,804 cases. [Paper](sefa/SEFA322.pdf) · [Peer review](review/sefa322-peer.md) |
| PRA | 235 | A halting history yields an ordinary refutation by printing Horn derivations. The opposite direction used for determination is a fixed PRA proof. [Paper](pra/determination.pdf) · [Peer review](review/pra-peer.md) |
| PA | 184 | A halting history yields an ordinary refutation for the pinned Foundation proof predicate. A fixed PA proof supplies the other direction needed for determination. Full two-way calibration inside SEFA remains open. [Paper](pa/SEFA-PA184.pdf) · [Text](pa/SEFA-PA184.md) · [Peer review](pa-peer/REVERSE-FOUNDATION-REVIEW.md) |
| Zermelo set theory | 1,480 | For ordinary flat Hilbert proofs of Z with Infinity, Foundation and full Separation, the paper obtains the numerical theorem already in EFA. [Paper](z/Z1480-SEFA.pdf) · [Review](review/Z1480.md) |
| ZF | 192 | Chang's literal table, together with the marked-model construction carried out inside ZF, gives the ordinary ZF numerical theorem. [ZF corollary](zfc/ZF192-COROLLARY.pdf) · [Text](zfc/ZF192-COROLLARY.md) |
| ZFC | 192 | The same table gives the ordinary ZFC numerical theorem. The object proof uses the constructible universe inside a set model of ZF. The corrected simulation bound includes the independent tape padding. [Paper](zfc/SEFA-ZFC192.pdf) · [Correction](zfc/CORRECTION.md) · [Peer review](review/zfc-peer.md) |
| C₀ | 198 | The paper gives both directions of ordinary calibration for each of two literal tables. The review covers the witness argument and resource bounds on the inherited tape contracts. Both offline implementation replays passed. [Replay](c0/REPLAY.json). [Paper](c0/C0-198-SEFA.pdf) · [Peer review](review/c0-peer.md) |
| NF | 173 | The paper derives ordinary NF inconsistency from a literal halt in SEFA. NF proves the converse on its own Frege number field, which suffices for numerical determination. [Paper](nf/NF173.pdf) · [Review](review/nf173-peer.md) |
| NF + AxCount | 182 | A finite comprehension compiler, the marked chart and a synchronized search give the numerical theorem in native arithmetic. The review checks the missing zero-argument case. [Paper](axcount/AxCount182-SEFA.pdf) · [Review](axcount/PEER-REVIEW-182.md) |
| NF + CS | 197 | The theorem uses the omega of the interpreted Mac Lane model. It is conditional on the unrefereed v15 PRA comparisons for unrestricted CS. The countervaluation uses exactly the reduced calculus. [Paper](nfcs/NFCS197.pdf) · [Object proof](nfcs/OBJECT-BRIDGE.md) · [Review](review/nfcs197-peer.md) |

Each result is a mathematical paper argument. No entry here claims a proof-assistant verification of the complete SEFA theorem. The conclusions for PA and PRA concern proofs of numerical values. They can be obtained without proving in SEFA that every ordinary refutation makes the particular machine halt.

## Check the evidence

From the repository root, run

```sh
python -B research-notes/sefa-bb-determination-20261127/review/check_tables.py .
node machines/pa184/verify.cjs
python -B machines/pra235/pra235/check.py
```

The first command checks twelve distinct transition tables, including two for C₀. ZF and ZFC use the same file. The check verifies the state and row counts, start and halt controls, and rejects a duplicate row in each file. Its output can be compared to the [recorded hashes and counts](review/table-bindings.json). The [Z replay](z/NOTES.md) checks all 3,022 covered raw transitions, and the [SEFA322 replay receipt](review/sefa322-runtime-replay.json) records the dispatch checks.

[Version 2.0 release record](RELEASE.md) · [Proof inventory](EVIDENCE.md) · [Source applications](SOURCE-APPLICATIONS.md) · [Findings and corrections](FINDINGS.md) · [Reproduction commands](REPRODUCTION.md) · [Scope and definitions](PROJECT.md) · [File hashes](SHA256SUMS.json)

The [original author files](author-originals.zip) retain the submitted bytes of manuscripts and scripts whose relative links or data paths changed during archiving. The version 1.0 tag preserves the previously published manuscripts and reviews.
