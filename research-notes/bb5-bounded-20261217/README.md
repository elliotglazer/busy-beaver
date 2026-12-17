# The hard cases of BB(5) in bounded arithmetic

17 December 2026 · Research note

[Read the paper](bb5-bounded.pdf) · [LaTeX source](bb5-bounded.tex) · [Skelet #17 simulator](check-skelet17.js) · [Replay data](skelet17-check.csv) · [SHA-256 checksums](SHA256SUMS)

The [bbchallenge collaboration](https://arxiv.org/abs/2509.12337v2) established $\mathrm{BB}(5)=47{,}176{,}870$ in Coq/Rocq. This note asks whether the existing proof can be carried out in $B=I\Delta_0+\Omega_1$ or in $\mathrm{EFA}=I\Delta_0+\exp$. Halting means existence of a complete, explicitly written computation ending at the first halt.

## Main argument

An alleged halting history gives a bound on the tape already used. For Skelet #17, a checkpoint with parameter $M$ contains $M$ visible copies of a two-cell word. The next stage uses at most $3072M^3$ steps by the argument in §3. A last such checkpoint in the proposed history would therefore have a later one. For the shift-overflow machines, §4 instead tracks the occurrence of a row within the supplied history. This avoids constructing an exponentially long list of increments.

The analysis gives a paper argument for the main reductions. Section 5 outlines the remaining translation of the [classification](https://github.com/ccz181078/Coq-BB5/tree/b295161e830cfb0698e6eff667afce8917ca1423). The full enumeration has not been rerun here. A complete proof in either weak arithmetic remains to be established.

## Reproduce the finite test

Run from this directory using Node.js 18 or newer. No packages are required.

```sh
node check-skelet17.js 4
```

Compare standard output with [the CSV](skelet17-check.csv). The simulator starts on a blank tape, follows the raw transitions and checks the tape and state at each physical return. It independently evaluates the ordinary and exceptional return formulas. The four stages end at steps 11,924, 723,451, 45,202,082 and 2,871,178,953. These are checkpoints of one nonhalting machine. The test checks the formulas on those stages only.

For a shorter replay use `node check-skelet17.js 3`. To rebuild the PDF with a TeX installation containing the listed packages, run `tectonic bb5-bounded.tex`. The checksums refer to the archived bytes, since PDF metadata can vary between builds.
