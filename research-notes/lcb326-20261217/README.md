# Limit club Berkeley in 326 states

[Transition table](machine.tbl) · [Compact table](machine.tm) · [Paper](LCB326.pdf) · [LaTeX](LCB326.tex) · [Verifier](verify.py) · [Replay](replay.txt) · [Checksums](SHA256SUMS)

**17 December 2026.** This lowers the direct bound for **ZF + a limit club Berkeley cardinal** from [511](../lcb511-20261212/README.md) to **326** working states. There is no Choice axiom. The definition follows [Bagaria, Koellner and Woodin, Definitions 3.8 and 3.9](https://par.nsf.gov/servlets/purl/10149501). The cardinal is club Berkeley and a limit of Berkeley cardinals.

## What is proved

Let $T$ be the theory above, $H$ the statement that this literal table halts on the blank tape, and $\mathrm{Con}(T)$ ordinary consistency with cuts. The [paper](LCB326.pdf) gives

- $\mathrm{EFA} \vdash H\to\neg\mathrm{Con}(T)$ by reading an ordinary refutation from a supplied halting history.
- $\mathrm{ZF} \vdash \neg H\to\mathrm{Con}(T)$ by constructing a set model from consistency of the searched calculus.
- $\mathrm{EFA}+\mathrm{Con}(T) \vdash \neg H$ and, uniformly for every $b$, there is no $T$-proof of $\mathrm{BB}(326)\le b$. In particular no numerical value of $\mathrm{BB}(326)$ is provable in $T$.

The entire numerical argument is conditional on consistency. The second implication supplies a single fixed proof inside $T$. There is no need for EFA to find a run from an arbitrary refutation. Excluding a $T$-proof of halting itself follows under arithmetic $\Sigma^0_1$-soundness.

This is a **paper proof with executable finite checks**. The new table and the metatheory argument have no separate Lean verification. The paper identifies the exact parts of the upstream formalization used in the argument.

## What changed

The fourth axiom uses one set $U$ for both tasks. A singleton asks for critical points above its member and below one bound chosen before any test graph. The least such bound argument yields a Berkeley cardinal. A club forces the critical point into the club. The paper proves the graph translation, including the regularity argument and the construction of elementary embeddings without Choice.

The table uses [James Chang’s B279](https://github.com/jamesyc/OpenTuring/tree/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6/B279) with a new axiom emitter and uses the shared-subtree approach from [Reinhardt 273](../reinhardt273-20261217/README.md). Of the first 172 states only the action on 1 at state 170 changes. The new 154 states encode the replacement. At the register level 2,626 instructions outside the replaced block agree under relocation. All 6,835 sites in the new block reduce to 1,114 semantic operations and 150 skips. The verifier compares the first three formulas to B279 and checks the fourth with independent variable names under all binders.

## Replay

Use Python 3.10 or later with assertions enabled. The standard library suffices. Run from this directory with a fresh output directory name.

```sh
python verify.py --emit rebuilt
```

The script first reconstructs both tables from [the layout](layout.json) and [the donor inputs](donor). It then reads the two-symbol actions, checks the 72,604-step blank startup, recovers all 9,461 register instructions at two tape cuts, factors the emitter and checks the formulas. It also runs every instruction on three full tape frames. The unbounded register proof is in Section 3 of the paper. The optional output includes both regenerated tables, `operations.txt` and `axioms.json`. Without `--emit`, the script only checks the files. Expected output ends in `PASS`.

In [machine.tbl](machine.tbl) the columns are read-0 and read-1. States start at 0 and `---` at (157, 0) is the only halt. The compact export uses A–Y for 0–24, a–z for 25–50, bracketed decimal indices thereafter, and `0RZ` for the stopping action. The step entering halt counts. The LF-normalized SHA-256 of `machine.tbl` is

```text
1081850823e05ac04e431493b0a4bf2891e4171c34e2b2b7ecbe4ae209289940
```

## Provenance

The bundled [donor table](donor/berkeley-279.tm) and [address data](donor/DecoderData.lean) are from [B279/data](https://github.com/jamesyc/OpenTuring/blob/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6/B279/data/berkeley-279.tm) and [B279/formalization](https://github.com/jamesyc/OpenTuring/blob/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6/B279/formalization/Berkeley_279/Machine/DecoderData.lean) at the same pinned revision. [James Chang’s MIT notice](donor/LICENSE) accompanies these inputs and the derived table. The verifier uses the Lean data as an address book. It computes the instructions from the physical tables.
