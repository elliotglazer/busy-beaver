# Z222 from Chang's bounded K hull

November 28, 2026. The smallest binary machine in this checkpoint has **222 working states**. It saves 43 states against Z265 and leaves a gap of 30 to Chang's ZF192. The intended statement is that the blank-tape machine halts exactly when ordinary first-order Zermelo set theory is inconsistent. Here Z includes Infinity, Foundation and full Separation. The ordinary consistency argument is a manuscript proof, and the exact machine has reproducible finite implementation checks.

| Binary table | Native gate operations left in place, out of 141 | States before merging | Working states | Gap to ZF192 |
|---|---:|---:|---:|---:|
| [Smallest table found](results/Z222.tm) | 116 | 239 | **222** | 30 |
| [More of the original gate in place](results/Z224.tm) | 135 | 242 | **224** | 32 |
| [Separate Extensionality head](results/Z231.tm) | 129 | 252 | **231** | 39 |
| [Previous Z265](../z-power-fold-20261127/README.md) | 47 | 296 | 265 | 73 |

In every row the donor also supplies its 164 operations before the gate. State numbers begin at zero. Each working state has two read-symbol rows. The halt label is the first unused state number. The Z222 table has 444 transitions and SHA-256 `b206f50ef88c671bee99789ddd79c2a0297a421d27474da08b43d11d66cc1506`.

## The change to K

Previously any witness to R(u,v) triggered a collection request in Chang's hull. We restrict this one premise to witnesses satisfying v⊆u∪{u}. The returned witness can still be any R-witness in the hull. The point and predecessor-support clauses retain their original meaning. The numerical machine also enforces Extensionality. Its cheapest implementation shares the logical head for vacuous quantification of primitive equality.

The restriction still admits v=u, for diagonal comprehension, and v=u∪{u}, for Infinity. Requiring v⊆u alone admits the hereditarily finite universe. For the upper reduction, interpret sets by well-founded pointed graphs up to bisimulation in ordinary Z. An eligible v has a graph presentation using at most two extra nodes over the carrier used for the preceding hull member. All supported outputs on that bounded carrier can be collected with Power Set and Separation. For the lower reduction, the diagonal instances give pointed power comprehension. A suitable successor relation gives a transitive inductive set omitting itself. These suffice to interpret ordinary Z, including full parameterized Separation and Foundation. [Proof of both directions and numerical calibration](INTERPRETATION.md) · [Independent review and rejected alternatives](REVIEW.md)

## Where the states went

Z265 rebuilt most of the native formula word. Z222 changes just the two half-open intervals [8,10) and [66,89) relative to the start of the gate. These 25 old instructions are replaced by spans of 49 and 54 instructions. The full formula takes 219 instructions. Phrases inside the replacements reuse original multi-instruction decoder routines when the source addresses and register exits check. Z224 retains more instructions in place, but the resulting layout has two more physical states.

The Z222 projection has 182 working-state classes that contain an original donor control ID and 40 that consist solely of introduced controls. This accounts for its gap: 40 new-only classes less 10 fewer donor-containing classes gives 30. The corresponding figures for Z265 were 168 and 97. The rewritten dispatcher retains its original ID in this accounting. The counts describe the origin of state IDs and allow sharing between old and new routines. [Exact receipts](verification.json)

## What the executable checks cover

* The empty-edit control reproduces every one of the 384 transitions in the pinned ZF192 table.
* A separate first-order specification checks the scoped numerical K formula for distinct argument labels and for the equal-label branch. The unrestricted original gate fails comparison with the new specification.
* The assembler checks the literal untouched instruction regions, the complete word emitted by each replacement and each retained edge entering a patch. For Z222 it replays 9,682 selector and return windows at 4,239 live native source sites, including the branch outcomes of register decrements.
* The verifier regenerates the literal table and compares each of 454 covered source state/symbol transitions with the saved projection. It matches the entire tape and head through the 44,269-step blank startup and rejects a changed initial write.
* The unbounded arithmetic kernel and proof-search interpretation use the inherited donor arguments. There is no end-to-end Lean or internally checked PRA proof of the ordinary Con(Z) equivalence for Z222.

To reproduce the three artifacts, use a checkout containing this directory together with the sibling z-power-fold-20261127 and z-diagonal-chang-20261127 directories. From this directory run

    python -B verify_release.py

The [release parameters](release.json) specify each splice, native layout and folding seed. Each table has a serialized formula, instruction stream and projection certificate in [results](results). The [search record](search-record.json) records successful runs, including controls. These sizes are observed upper bounds. [Pinned donor source in this repository](../../machines/zf192/zf192.tex)
