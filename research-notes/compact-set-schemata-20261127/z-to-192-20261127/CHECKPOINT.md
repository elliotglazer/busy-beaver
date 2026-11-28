# Research checkpoint

Three different calibrated theory frontends share the ordinary Hilbert stack proof interpreter. The counts below refer to literal two-symbol blank-tape tables, with one terminal label beyond the working states. Use ordinary classical Z with Foundation, Infinity and full parameterized Separation, without Replacement or Choice. All consistency equivalences here are paper-level syntactic transfers, with executable checks on the finite implementation.

| Theory and table | Working states | SHA-256 |
|---|---:|---|
| Two-bound sandwich, fused-hill.tm | 1338 | 4133e75f45430f69e8fb9179c2284d8a9b69ebf2acd1b4c6ab7464269c886fad |
| Unary power, separate Extensionality and Infinity, power/fused.tm | 1338 | 091b1f44e0c251aa025157696d6995094c0e545c8bd750da523e6155ba4c30b2 |
| Rigid unary sandwich and ordinary Infinity, unique/fused.tm | 1333 | 59487161d5e16d324db647311fec03afb90ce5535bdbaec4c4821394f4f1d1da |

The released predecessor is Z1480. SCHEMA.md also records the two-bound 1,346-state first fold. POWER-BOUND-INTERPRETATION.md proves the unary interpretation. UNIQUE-POWER.md replaces global Extensionality with the local uniqueness forced by the single power scheme. PRA proves ordinary Con(Z) equivalent to absence of a full finite blank halting history in each row, by the two syntactic translations composed with the finite proof search and tape correspondence. The two-bound transfer section gives an elementary strengthening for its specified flat proof format. The present unary notes assert PRA.

For the 1,333-state result, the raw 1,874-state source produced a startup run of 40,668,583 steps. Coverage checked 299 emits, 189 returns, 816 kernel contexts and 2,702 raw equations. The independent Python checker rejected a flipped initial write. The ROM has 40 rules and 4,487 bits. The semantic replay decodes every rule back to an independently fixed tree code, tests all 40 instantiated record heads on 240 positive and 480 negative cases, and runs the actual new schema proof for the false filter (58 bits, 77,789 VM instructions). The proof fails with the wrong concluding goal or a truncated field. This fixture exercises the schema with an inhabited proof and makes no assertion that Z has a refutation.

From this directory, with Node 24 and Python 3:

    node semantic.mjs sandwich
    node semantic.mjs power
    node semantic.mjs unique
    node cost.mjs
    node chang-cost.mjs
    node unique/fused-fold.mjs
    python unique/check_fused.py fused
    node power/fused-fold.mjs
    python power/check_fused.py fused
    node fused-fold.mjs
    node fused-hill.mjs
    python check_fused.py fused-hill

Each fold writes its table, coverage, mask and quotient map inside its own subdirectory. Source-level semantics are in schema.mjs and semantic-{sandwich,power,unique}.json. Physical source, checker, raw covered table, literal rows and maps are in the corresponding table directory. Only read access to the adjacent z1618-20261127 and efa-fused-20261127 backends is needed. CHANG-GATE.md and chang-circuits.json specify the separate Chang frontend, its numerical cost and its outstanding logical and physical obligations. No 192-state Z table or kernel-checked composite proof is claimed.
