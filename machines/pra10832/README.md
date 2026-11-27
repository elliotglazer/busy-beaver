# PRA10832: direct ordinary-consistency baseline

The paper argument establishes

\[
\mathrm{PRA}\vdash \operatorname{Nonhalt}(M_{10832})\leftrightarrow\operatorname{Con}(PRA).
\]

PRA is first-order primitive recursive arithmetic with all finite primitive-recursive function descriptions, defining equations, successor axioms, and parameterized quantifier-free induction.

These are paper results under [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), with tracked author verification and an independent coordinator-agent source/mathematics review. They are not Lean certifications or minimality claims. Each machine is deterministic, has two symbols, starts in state 0 on a blank two-sided tape, and uses a separate halt label excluded from the state count.

The manuscript gives explicit syntactic proof translations, a complete ordinary first-order theory presentation, the exact certificate calculus, bounded search arguments, arbitrary-stack compiler invariants, and literal single-step rectangular tape histories. The original proof predicates allow arbitrary intermediate first-order formulas. No external consistency assumption is used to establish the equivalence.


## Frozen release

- [10,832-state literal table](rom/ordinary-rom.tm), SHA-256 72896f59552bebbab3c4cd90fa29486cc29a1bf53bb88d8ab81f5982bf65a95f.
- [Complete manuscript TeX](pra10832.tex) and [PDF](pra10832.pdf).
- [Exact project scope](PROJECT.md), [claim/application inventory](INVENTORY.md), [findings](FINDINGS.md), and [artifact hashes](MANIFEST.json).
- [Release record](../../releases/pra10832-pra-v1.0.md) at tag `pra10832-pra-v1.0`.
- [Independent source and composition review](../../evidence/direct-theory-review-20261127/ROOT-MATH-COMPOSITION-REVIEW-v2.md) and [final artifact review](../../evidence/direct-theory-review-20261127/FINAL-ARTIFACT-REVIEW-v3.json).
- [Clean publication-copy reproduction](../../evidence/pra10832-release-reproduction.json).

This is a large direct baseline. It does not establish a competitive state record or upgrade a smaller historical candidate. Reproduction instructions are in [APPLICATIONS.md](APPLICATIONS.md).
