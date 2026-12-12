# Review of the pointed-adjunction bounds

The checkers and papers in this directory concern [one table](efa/release147/machine.tm). The previous 187-state implementation has a different scheduler. The [proof index](README.md) gives the conclusions for each arithmetic and the separation results.

## Finite replays

We reproduced the following values with assertions enabled in an isolated copy of the release. [File digests](SHA256SUMS) include final newlines.

| Check | Result |
|---|---|
| 147-state table | 294 rows, SHA-256 `be34bae34ef34105629d4da5cf606e5a624552bcb2e2a68f90fc978cf94eb478` |
| Regeneration | [Pinned PA141 and the splice](efa/release147/make.py) reproduce the table and the 135-character word |
| Physical controller | [Blank startup and register interface](efa/release147/verify.py) pass 1,725 instruction pairs, 4,233 legs, 268,609 moves and 20 negative tests |
| Separate traversal | [Independent parser and controller](b/check_three.py) reproduce [the receipt](b/B147-receipt.json) and report no unused bit arms |
| Logical gate | All 32 matrix assignments checked, plus the [point and constructor tests](calculus-syntax/replay147.json) |
| Derivation | [Independent proof replay](calculus-syntax/check_certificate.py) checks 11 goals, 35,084 steps and 107,848 formula nodes, with 11 corruptions rejected by the test suite |
| Previous scheduler | [187 check](b/check_b187.py) reproduces 44,181 startup steps, 3,966 register sites and 7,050 physical window cases |
| Size estimates | [Recurrence tests](b/check_separation.py) pass for 1,048,576 inputs and a [second implementation](arithmetic/check_counts.py) passes on 300,000 |

The derivation checker accepts the stated logical macros. Propositional steps use truth tables with at most thirteen opaque atoms. The [basis derivations](calculus-syntax/basis.py) and [written admissibility proof](calculus-syntax/proof.md) explain how these steps are justified. The checker does not verify a compiler for every internal proof code.

## Points checked by a second argument

**Renewals.** The [scheduler proof](efa/release147/PROOF.md) uses four saved entries at each AX, including one protected initial value. The next forced command clears the exposed value before it could enter a detachment. On a collision the compulsory field is read but the comparison against zero must miss. For the cursor estimate, $f(v)+g(v)\le b$ at $v\le N$ follows from $K(b+1,0)=N+1$. The digit estimate holds at zero since $S(2y+3)-(2K(2,y)+2)=(y+1)^2$. For the short final case $t=1$ use $u_2\ge w$ and $u_2\le p+1$, hence $p\ge w-1$.

**Logic.** The old 187 gate uses positive incidence. The new gate uses negative incidence. When the two old input labels coincide, use a fresh empty witness as the old container by irreflexivity. Equality substitution at the saved point is a logical derivation for the actual printed formula. It needs no truth evaluation over an unbounded domain. The [finite target](b/finite-U.md) can be interpreted in Q either through the restriction of AS or through the list interpretation in bounded arithmetic.

**Metatheory.** The written output of the Q proof printer must be short even if the input trace is very long. For 187 a lower bound on net stack growth across completed candidates suffices. For 147 only the final renewal supplies proof lines. A halving estimate on rapid steps and an independently decreasing remainder along slow steps bound the number of commands there. In both cases the small formula trees, shared closed lines and retention of cuts give polynomial output in the bit length of elapsed time. These checks are needed for the separation, while the B numerical bound requires only polynomial output in the size of the supplied history.

This was an AI-assisted paper review with independent checks by separate agents. It does not supply human peer review or a proof-assistant verification of the unbounded arguments.
