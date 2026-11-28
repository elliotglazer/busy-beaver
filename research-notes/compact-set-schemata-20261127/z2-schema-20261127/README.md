# Compact effective schemas for second-order arithmetic

The [membership formulation](MEMBERSHIP.md) uses a single relation and has the most direct connection to a Theory K frontend. The [two-sorted pairing formulation](SCHEMA.md) is the shortest measured grammar. Both have primitive-recursive ordinary refutation translations in both directions with Simpson-style Z₂. These are paper-level calibrations. The executable checks cover encodings, negative models and schema instantiation.

| Frontend | Nonlogical vocabulary | Template bits, with stops | File bytes |
|---|---|---:|---:|
| Pair2 | Two-sorted pairing and incidence | 176 | 22 |
| Membership, short seed | Membership | 324 | 41 |
| Membership, two witnesses | Membership | 348 | 44 |
| Single application | Binary application | 452 | 57 |

Run the three standalone Python commands in this directory:

    python measure.py
    python sanity.py
    python instantiate.py

The first rebuilds and round-trips the four ROMs; the second checks the Quine countermodel and finite Kuratowski codes; the third builds an impredicative Separation instance with an explicit free parameter and binder shadowing. The template format assumes a shared proof frontend. The subsequent literal-machine build is documented below.

## Literal baseline

An isolated [actual binary build](literal-build/README.md) now implements the relation-only frontend. It has 1,366 working states. The 4,745-bit machine calculus ROM and 41-byte abstract schema belong to different encoding layers. [Literal table](literal-build/driver/fused.tm) · [binding and quotient receipt](literal-build/driver/baseline-receipt.json).
