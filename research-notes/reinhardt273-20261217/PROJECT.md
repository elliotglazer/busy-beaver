# Project statement

## Scope and notation

R273, 17 December 2026. This is a public research supplement for the ordinary first-halting-time Busy Beaver table. It leaves the earlier releases and the beeping problem untouched. The machine uses a two-way infinite, initially zero tape, nine simulated unary registers, two symbols, initial working state 0 and 273 working states. A missing transition enters halt in one step. Inspect [the actual table](R273/machine.tbl), [proof](R273/reinhardt273.pdf), [arithmetic argument](Arithmetic.pdf), and [research record](RESEARCH.md).

Use ordinary explicitly written proofs with unrestricted cuts and the [numeral conventions](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/December-11-bounds.md#the-two-proof-transformations) on the finite ordinals. Fix the elementary syntax operations there. A machine halt means that a finite history exists, interpreted on the ambient model's natural numbers. A numerical upper bound on BB means that every halting machine of the specified size enters halt within the bound. The quantifier ranges over all numbers of the model.

Let $T$ be ZF with a binary graph for an elementary self-map of the universe, total, single-valued and moving at least one set. Elementarity ranges over all pure membership formulas with parameters. The expanded language is allowed for Separation and Collection. No choice principle is included.

## Targets and dependencies

- **T1.** In EFA, derive an ordinary $T$-refutation from a supplied R273 halt.
- **T2.** In $T$, derive $\mathrm{Con}(T)$ from R273 nonhalting.
- **T3.** In EFA, prove that $\mathrm{Con}(T)$ is equivalent to the absence of $T$-proofs assigning a numerical upper bound to BB(273). The same holds for exact values.
- **T4.** With the additional mathematical input of the linked arithmetic conservation manuscript, give the seven implications in §3 of [the supplement](Arithmetic.pdf). The hypothesis in each implication is still $\mathrm{Con}(T)$.

The calculations pin down the implementation. Logical completeness, the interpretation and the formalized arithmetic are paper arguments. This supplement does not settle consistency, a uniform reverse implication in EFA, or unconditional two-sided independence from ordinary consistency. The guide and checks are prepared as a research contribution to the public Busy Beaver repository. No historical tags are changed.
