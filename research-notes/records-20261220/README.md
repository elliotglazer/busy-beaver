# Four numerical Busy Beaver bounds · 20 December 2026

Each construction starts in state 0 on a blank two-way binary tape. Counts exclude a separate halt destination. The halting transition counts as a step. For a theory T in the table, EFA + Con(T) proves that for every n at least the stated size and every b there is no T-proof of the numerical upper bound BB(n) ≤ b. This rules out an exact value. The consistency statements use ordinary proofs with unrestricted cuts.

| Theory | Working states | Argument | Evidence |
| --- | ---: | --- | --- |
| ZF with a Reinhardt cardinal | [225](R225/machine.tbl) | [Paper](R225/transfer.pdf) · [TeX](R225/transfer.tex) | [Replay archive](R225/R225-evidence.zip) · [Extended table](R225/machine.tm) |
| Zermelo set theory | [194](Z194/machine.tm) | [Paper](Z194/Z194.pdf) · [TeX](Z194/paper.tex) | [Replay archive](Z194/Z194-evidence.zip) · [Audit](Z194/audit.md) · [Word](Z194/word.txt) |
| PRA / IΣ₁ / RCA₀ / WKL₀ | [147](PRA147/machine.tm) | [Paper](PRA147/PRA147.pdf) · [TeX](PRA147/paper.tex) | [Replay archive](PRA147/PRA147-evidence.zip) · [Audit](PRA147/audit.md) · [Word](PRA147/word.txt) |
| SEFA | [181](SEFA181/machine.tm) | [Paper](SEFA181/Scaled.pdf) · [TeX](SEFA181/Scaled.tex) | [Replay archive](SEFA181/SEFA181-evidence.zip) · [Audit](SEFA181/audit.md) · [Word](SEFA181/word.txt) |

## Proof scope

* **Reinhardt.** The decoder realizes the same 4,823 instructions as [R229](../reinhardt229-20261217/README.md). EFA proves equivalence of halting by a bounded replay in each direction. Section 4 applies the [earlier paper, Section 11](../reinhardt229-20261217/reinhardt229.pdf), with its conservation dependency, to ZFC + I0 and ZFC + I3 under the additional assumption Con(ZFR). The direct result for ZFR does not require that comparison or dependent choice. The packet includes the antecedent tables, their original manifests, and provenance and license notices.
* **Zermelo.** The fifteen rows separate truth of an existential formula from the selection of a particular witness. An exact product and one closed column suffice for the construction with pointed graphs. The two directions have different bases. EFA proves that consistency implies divergence. Zermelo set theory proves the converse by constructing a set model and checking every coded instance of Separation.
* **Primitive recursive arithmetic.** Removing the Laver operation frees one input of the iterator. A paired iteration gives predecessor. The paper proves in EFA that divergence is equivalent to ordinary Con(PRA). Each of the four numerical conclusions uses the consistency of that row's theory. The internal reverse step for the stronger presentations uses primitive recursive conservation.
* **Superexponential arithmetic.** SEFA means EFA plus totality of the tower of twos starting at one. Counting positive multiples recovers exact exponential from an unconstrained doubling scale. SEFA proves that divergence is equivalent to ordinary Con(SEFA). EFA proves the direction from consistency to divergence. The argument for numerical bounds needs the converse only as a fixed proof inside SEFA.

All four manuscripts are paper proofs with executable finite checks. The checks leave the unbounded inductions, interpretations and metamathematical proofs to the reader. Excluding a theory's proof of the false existential halting assertion by soundness uses an additional hypothesis. No optimality or proof-assistant verification is claimed.

## Reproduction

Extract each archive separately and run the listed commands from the directory containing its machine table, using Python 3.10 or newer with assertions enabled. Solvers and network access are unnecessary. The [release manifest](SHA256SUMS) covers the tables, manuscripts, notes and ZIP files. Each archive has an additional manifest inside it.

| Directory | Commands |
| --- | --- |
| R225 | `python -I -S -B verify.py --frames` and `python -S -B support/R229/verify.py support/upstream --skip-probes` |
| Z194 | `python -B -S check.py` |
| PRA147 | `python -B -S check.py` and `python -B -S audit_pra.py` |
| SEFA181 | `python -B -S verify.py` and `python -B -S relink.py .` |

The R225 checks compare every register instruction and replay 19,292 additional tape examples. Z194, PRA147 and SEFA181 cover 3,984, 2,044 and 2,998 control sites respectively. All seven commands passed after extraction.

The last three machines build on [Gutin's NF130 controller](https://github.com/wlad-svennik/notes/tree/main/nf-bb130) and the [LT164 paper](../lt164-20261219/LT164.pdf). The [LT164 evidence](../lt164-20261219/LT164-evidence.zip) includes the controller companion under `micro/challenge/qc0-164`, and the bounds and proof translations under `transfer`. Credit for the earlier Reinhardt decoder and its license is preserved in `R225/PROVENANCE.md` in the archive. These are AI-assisted research results.
