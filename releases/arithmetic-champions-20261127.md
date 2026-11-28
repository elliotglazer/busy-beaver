# EFA, SEFA and bounded arithmetic, 27 November 2026

| Target | Table | Internal comparison | Evidence |
|---|---:|---|---|
| EFA | [1,737](../machines/efa1737/efa1737.tm) | Ordinary proof consistency iff full blank-tape nonhalting in EFA | [Manuscript](../machines/efa1737/efa1737.pdf), [checked predecessor invariant](../machines/efa1737/EFA1737-TRANSFER.md) |
| SEFA | [322](../machines/sefa322/sefa322.tm) | Paper argument for ordinary EA plus tower totality, using full histories | [Ordinary proof comparison](../machines/sefa360/TRANSFER.md), [resource bounds](../machines/sefa360/RESOURCES.md), [physical transfer](../machines/sefa322/TRANSFER.md) |
| B = IΔ₀+Ω₁ | [75,734](../machines/q75734/q75734.tm) | Ordinary Con(B) and Con(Q) via B's segmented-history predicate | [B transfer](../machines/q75734/RESULT.md), [prior 91,384-state transfer](../machines/b-bb100000-20261127/Q-SMALL-SH-TRANSFER.md) |

The EFA transfer shares its proof checker and ROM with the reviewed EFA1887. The 1,764-state intermediate fused the decoder return. The 1,737-state version restricts each emitter to the addresses of its actual predecessor instructions. The coordinator reproduced the exact tables and checked both projections.

For SEFA the machine constructs the two tower equations as terms. Ordinary first-order cut elimination is formalizable in EA plus superexponentiation. The [new proof](../machines/sefa360/TRANSFER.md) uses this theorem only after translating the finitely many induction instances in a supplied proof to universal clauses with explicit witness functions. The physical reduction and all 8,804 branch contracts have been replayed. The complete proof printer has yet to be implemented or independently certified. [Beklemishev, section 2](https://www.phil.uu.nl/ozsl/articles/beklemishev03.pdf)

The B paper uses a five-cell window invariant at every canonical phase entry and the earlier proof-notation comparison. The conventional full-history statement in B remains open. The SEFA and B papers should be cited with their stated scopes.
