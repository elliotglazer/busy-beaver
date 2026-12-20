# Finite and uniform reflection in 158 and 171 states

These constructions use the proof search of [PRA147](../records-20261220/PRA147/PRA147.pdf) to study how much strength one or two extra equations can express. The results are separate from the four named wiki records.

Start with $R_0=I\Sigma_1$. At each successor stage add uniform $\Sigma_1$ reflection for the preceding theory. In ordinary terms, every computer search that the previous theory proves successful has a finite witness. We use a fixed universal computation predicate and explicit proof codes with unrestricted cuts. The limit $R_\omega$ admits each separate numeral instance from the finite stages. The next stage $R_{\omega+1}$ adds one reflection assertion for the entire union.

| Theory | Binary working states | Rows | Postfix symbols | Files |
|---|---:|---:|---:|---|
| $R_\omega$ | [158](Jump158/machine.tm) | 10 | [183](Jump158/word.txt) | [Paper (LaTeX)](Jump158/paper.tex) · [Arithmetic proof (PDF)](AckermannClosure.pdf) · [Audit](Jump158/audit.md) |
| $R_{\omega+1}$ | [171](Tri171/machine.tm) | 11 | [241](Tri171/word.txt) | [Paper](Tri171/Tri171.pdf) · [Source](Tri171/paper.tex) · [Audit](Tri171/audit.md) |

Each machine starts in state zero on a blank two-way infinite tape with two tape symbols and a separate halt state. These are upper bounds. The unbounded arguments are written proofs. The accompanying programs verify finite claims only. No proof-assistant verification is claimed.

## What the extra equations do

The 158-state program lets every represented function determine a new table. Each subsequent function can use that table. A single 41-symbol equation therefore allows any fixed finite number of iterations, even with both axes unspecified. The first positive row need not be monotone, so the proof moves up one row before using the table as a bound.

The 171-state program makes the stage an input to a single ternary operation. One equation gives its value at stage zero. A second recurses on stage, row and column. Capped finite tables recover a canonical solution from arbitrary values on the positive-stage axes. The resulting uniform totality assertion implies consistency of the first theory and divergence of its 158-state machine.

## Scope

For each displayed pair $(S,k)$, EFA plus ordinary $\mathrm{Con}(S)$ proves that for all $n\ge k$ and $b$, $S$ has no proof that every halting $n$-state machine halts by time $b$. This excludes numerical Busy Beaver value proofs. Excluding a proof that the particular machine halts by soundness needs a further assumption such as arithmetic 1-consistency.

* For 158, EFA proves divergence equivalent to $\mathrm{Con}(R_\omega)$. The short paper and the audit supply the controller premise (C) in the longer arithmetic paper.
* For 171, EFA proves divergence equivalent to ordinary consistency of the relative primitive recursive function theory $P_G$. It also proves that $\mathrm{Con}(R_{\omega+1})$ implies divergence. PRA proves the reverse implication for $R_{\omega+1}$. Assuming this theory is consistent, the reverse implication is unprovable in EFA. For the numerical argument EFA can still append **one fixed derivation inside the target theory**.

## Proof dependencies

1. [Base calculus in 148 states](PRA148.pdf) ([TeX](PRA148.tex)). Both proofs refer to this historical nine-row implementation. The later 147-state machine has its own paper.
2. [Successive relative Ackermann recursions](AckermannClosure.pdf) ([TeX](AckermannClosure.tex)). Sections 2–8 prove the arithmetic calibration. Section 9 states the separate machine premise. The development name `relative/fast/narrow2-158` refers to the word and table in `Jump158`, identified by digest.
3. [Ternary table comparison](Tri171/Tri.md) ([finite checker](Tri171/TriCheck.py)) and [independent arithmetic review](TriReview.pdf) ([TeX](TriReview.tex)). The review also proves the obstruction to an EFA equivalence by a cut argument.
4. The [LT164 paper](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164.pdf) and [LT164 evidence](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164-evidence.zip) contain the earlier file induction, proof transformations and simulation bounds. The underlying controller comes from [NF130](https://github.com/wlad-svennik/notes/tree/main/nf-bb130).

## Replay from a clean directory

Extract the [evidence archive](Reflection-evidence.zip). Run these commands in its `Reflection` directory with standard Python 3 and assertions enabled. The checks do not require any solver.

```text
python -B -S PRA148/check.py
python -B -S PRA148/audit_pra.py
python -B -S Jump158/check.py
python -B -S lt-pa/ackcheck.py Jump158
python -B -S Tri171/check.py
python -B -S lt-weak/TriCheck.py
```

The archive contains the checkers, machine inputs, the base paper, the mathematical sources and internal checksums. For the current file links use this page. To build the 158-state paper cited as `Jump158.pdf`, run `pdflatex paper.tex` twice inside `Jump158` and name the result `Jump158.pdf`. The reviewed files `lt-weak/Tri.md` and `lt-pa/AckermannClosure.tex` retain their original bytes for the audit digests. The online copy of the ternary note adjusts only the links. Use the LT164 archive above for dependencies referred to by their development paths. [Release checksums](SHA256SUMS) cover the public files including the evidence archive.
