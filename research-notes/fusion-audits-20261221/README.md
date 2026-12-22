# Five consistency searches and their numerical Busy Beaver bounds

21 December 2026

**Result.** For each direct entry $(T,k)$ below, the paper argument gives

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
 \forall n\ge k\ \forall b\ 
 \neg\mathrm{Pr}_T\bigl(\ulcorner \mathrm{BB}(\dot n)\le\dot b\urcorner\bigr).
$$

Here the upper bound says that every blank-start binary machine with $n$ working states which halts does so within $b$ steps. The halt is a separate state. This also excludes any proof of an exact numerical value. Consistency refers to ordinary first-order proofs with unrestricted cuts, with the usual many-sorted presentation where appropriate. In particular, $Z_2$ has its full comprehension scheme. The result does not require a soundness hypothesis. Ruling out a proof of the machine's *halting* is a different question.

## Direct results

The machines and original calibrations are by R. Gutin. These papers address the additional weak-arithmetic and uniform proof-coding questions. There are five binary tables. The same 143-state table occurs twice because the two consistency hypotheses require different reductions.

| $T$ | $k$ | Paper | Machine and prerequisites |
| --- | ---: | --- | --- |
| Peano arithmetic | 140 | [PA140](PA140.pdf) · [TeX](PA140.tex) | [PA140 table](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/machines/PA140/machine.tm) and the controller paper |
| Second-order arithmetic | 141 | [Z₂141](Z2_141.pdf) · [TeX](Z2_141.tex) | [Z₂141 table](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/machines/Z2_141/machine.tm) and the controller paper |
| NF with the full axiom of Cantorian Sets | 143 | [NF+CS143](NFCS143.pdf) · [TeX](NFCS143.tex) | [143 table](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/nf-fiber-bb143/machine.tm) and the pinned interpretation cited in §4 |
| ZFC with a separate existence axiom for each finite Mahlo order | 143 | [Finite Mahlo](FiniteMahlo143.pdf) · [TeX](FiniteMahlo143.tex) | The same table, §§3–4 of NF+CS143 and the cited interpretation for the reverse direction |
| ZF, ZFC or predicative NBG with global choice, each separately | 145 | [ZF145](ZF145.pdf) · [TeX](ZF145.tex) | [ZF145 table](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/machines/ZF145/machine.tm) and the controller paper |
| $I\Sigma_1+\mathsf{LT}$ | 162 | [LT162](LT162.pdf) · [TeX](LT162.tex) | [LT162 table](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/lt-bb162/LT162.tm) and the [LT164 paper and evidence](https://github.com/elliotglazer/busy-beaver/tree/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219) |

**[Common controller proof](FusionController.pdf) · [TeX](FusionController.tex).** Its appendix encodes all 852 binary transitions and all 24 program rows of the three Fusion machines. It proves the two directions of the translation between literal halting and derivability of the numerical goal in EFA. Each of the three companion papers supplies its own interpretation of those rows.

In the last row, LT asserts that the periods of the first rows of the classical Laver tables are unbounded. The finite Mahlo row refers to the recursively axiomatized scheme. It must be distinguished both from a single Mahlo cardinal and from a single sentence quantifying over all orders inside the object theory.

## Additional assumptions for transfers

| Theories whose numerical proofs are excluded | States | Sufficient consistency hypothesis | Proof |
| --- | ---: | --- | --- |
| ZFC and ZFC + $V=L$ | 145 | Con(ZF) | [ZF145, §8](ZF145.pdf) |
| ZF, ZFC, predicative NBG, ZFC + one Mahlo cardinal | 143 | Con(NF+CS) | [NF+CS143, §8](NFCS143.pdf) |
| ZFC with, separately, a huge cardinal, a Woodin cardinal, $0^\sharp$, a subtle cardinal or a weakly compact cardinal | 162 | Con($I\Sigma_1+\mathsf{LT}$) | [LT162, §8](LT162.pdf) |
| ZFC + WA₀ in the bounded Separation and pure Replacement presentation | 162 | Con($I\Sigma_1+\mathsf{LT}$) | [LT162, §8](LT162.pdf) and [the LT164 argument](https://github.com/elliotglazer/busy-beaver/tree/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219) |

Each line uses EFA plus the hypothesis in the third column. In particular the 143 entry for ZF uses an additional assumption, and the 162 transfer does not cover I3.

## Why EFA suffices for the numerical step

1. Given a coded halting computation, print a contradiction proof in the indicated theory, with an elementary bound on the construction. Counting syntax is central here. A long expression need not be evaluated to the number it denotes.
2. In the object theory, establish once that divergence implies its own consistency. For an arbitrary proof code the argument must still work on internally coded formulas of nonstandard length. An external equivalence in the standard natural numbers alone leaves this step open.
3. EFA checks the first $b$ steps and pads the machine to $n$ states. Under consistency the prefix cannot have halted. A purported proof of the indicated bound would then give a proof of divergence and hence of consistency. Formalized second incompleteness rules that out. For the transferred bounds the papers specify the required internal implications or proof translations.

This separation avoids demanding an EFA proof of the full biconditional with ordinary consistency for every machine.

## Reproduction

The common source revision is [wlad-svennik/notes at 149f332fb84dfb1ba59ae2cac7aed308d2e6c690](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690). The [Fusion subtree](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion), [143-state subtree](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/nf-fiber-bb143) and [LT162 subtree](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/lt-bb162) are immutable references. The [earlier LT162 tree](https://github.com/wlad-svennik/notes/tree/fd878aad2ab6c8427c84cf23aa7f8e18d1384426/lt-bb162) agrees on all 25 files. Use Python 3.10 or newer with assertions enabled. The independent scripts need only the standard library.

The first two commands are self-contained in this directory. For the others set `NOTES` to the absolute path of the pinned checkout and `LT164` to the absolute path of the [LT164 evidence ZIP](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164-evidence.zip). Use the original LF checkout for the manifest tests.

```sh
python -B -I -S check_controller.py
python -B -I -S test_controller.py
python -B -I -S check_controller.py "$NOTES/fusion"
python -B -I -S verify_delta.py "$NOTES/lt-bb162" "$LT164" LT162.tex
python -B -I -S verify_translation.py "$NOTES/lt-bb162" "$LT164"
CHECKER="$PWD/check_nfcs.py"
(cd "$NOTES/nf-fiber-bb143" && python -B -I -S "$CHECKER")
```

| Machine | Startup steps | Counter sites | Controller phases |
| --- | ---: | ---: | ---: |
| PA140 | 432,506 | 1,928 | 2,833 |
| Z₂141 | 438,470 | 1,984 | 2,915 |
| NF+CS143 | 431,118 | 2,051 | 3,016 |
| ZF145 | 436,482 | 2,285 | 3,356 |
| LT162 | 432,506 | 2,904 | 4,266 |

All five finite comparisons passed. The fault tests rejected 15 mutations. The LT comparison verifies 38 literal substitution patterns and four translated gate cases, with 317 lines in each gate proof. For the upstream ZF145 finite checks use `python -B engine/verify.py` in `fusion`. The per-machine shell launcher in this revision still names ZF146.

See the [controller check](controller-audit.md), [PA notes](PA140-audit.md), [additional independent Fusion review](Fusion-audit.md), [NF+CS review](NFCS143-audit.md) and [LT review](LT162-audit.md).

## Scope of the Lean checks

A fresh Lean 4.35.0 build of the pinned [Fusion proofs](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/proof) passed kernel replay for 102 + 20 modules for PA140, 102 + 20 for Z₂141 and 104 + 27 for ZF145. The two counts in each pair cover the machine and the model respectively. Each case rejected modifications of one byte of its machine and of its word.

A separate source build of [FiniteMahlo143](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/nf-fiber-bb143/proof/FiniteMahlo143.lean) checked the 488 modules in the dependency closure of `Fiber.verified143` using Lean 4.35.0 and the pinned Mathlib dependencies. The build passed `leanchecker` for the combined endpoint and the eleven auxiliary targets in [the reproduction script](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/nf-fiber-bb143/reproduce.py). It also passed the separate [word check](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/nf-fiber-bb143/CheckWord.lean). The reported axiom dependencies of the combined theorem are `propext`, `Classical.choice` and `Quot.sound`.

This endpoint identifies blank-tape halting with a first-order refutation of NF+CS, equivalently with a refutation at **some finite Mahlo level**. The nonhalting statement quantifies over the consistency of **all** those levels. The same 143-state table has SHA-256 digest `d8c652ec52a2a6030987d19c4077db031afb911451ddb32a8503a4edb5c4f745`.

To reproduce the checks, use a clean copy of the pinned sources, Lean 4.35.0 and `leanchecker`. Choose a fresh output directory for the second build. The second command prepares dependencies with Lake. For our run we added `--prepared` with the pinned dependencies already on `LEAN_PATH`.

```sh
(cd "$NOTES/fusion/proof" && python3 -B build.py)
(cd "$NOTES/nf-fiber-bb143" && python3 -B reproduce.py --target FiniteMahlo143 --jobs 2 --out build-143)
```

The Lean checks concern Gutin’s upstream declarations. LT162 has a separate finite replay and paper proof here. The elementary proof transformations, the internal proofs and the EFA deductions in this collection are mathematical arguments. Neither the finite scripts nor a kernel replay of upstream declarations checks those new deductions end to end.

All manuscripts use `amsart`. Compile each source with pdfLaTeX three times to resolve cross-references. [SHA256SUMS](SHA256SUMS) records this directory’s release files excluding the manifest itself.
