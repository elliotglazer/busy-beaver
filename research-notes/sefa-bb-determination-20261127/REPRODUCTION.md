# Reproducing the finite checks

The checks in this packet ran with Python 3.14.7 and Node.js 24.22.3 on Windows. Git 2.50.1.windows.1 preserves the literal table bytes. The commands below start at the repository root unless they say otherwise. Python's `-B` avoids writing import caches.

| ID | Command or procedure | Recorded result and scope |
|---|---|---|
| V01 | `python -B research-notes/sefa-bb-determination-20261127/review/check_tables.py .` | Recomputed all ten table digests, working states, start and terminal controls. Each deliberately duplicated transition was rejected. [Exact output](review/table-bindings.json) |
| V02 | `python -B research-notes/sefa-bb-determination-20261127/review/verify_packet.py .` | Checks the release hashes, literal table fingerprints in the manuscripts, and every stored phase-duration vector in the three NF-family programs. The minimum constant is 24 in each of the 3,932 NF and 4,485 AxCount cases, and 22 in the 5,750 CS cases. The checker rejects a zero constant and a negative variable coefficient. These checks establish positivity for the stored affine formulas. The upstream phase proofs identify them with literal costs. |
| V03 | From `machines/sefa322`, run `python -B verify.py ../sefa360 ../../research-notes/k215-optimization/lanes`. | 8,804 contract cases, 650 covered transition rows, 128,704 startup steps. The runtime field can vary between replays. The finite guarded equality proof has 181,513 rows. [Replay receipt](review/sefa322-runtime-replay.json) · [SEFA paper](sefa/SEFA-ORDINARY-BB322.md) |
| V04 | `python -B machines/pra235/pra235/check.py` | 3,954 source sites and 5,117 symbolic cases; 128,812 initial steps. The changed terminal leaf is rejected. The maximum of 542 counts contracted actions. [Source](../../machines/pra235/pra235/check.py) |
| V05 | `node machines/pa184/verify.cjs` | 368 transition rows, 3,812 source sites, 6,776 scenarios, 3,810 checked jumps and 44,181 initial steps. The Foundation proof predicate and its code-size bounds are reviewed separately. [Source](../../machines/pa184/verify.cjs) |
| V06 | From the packet's `z` directory, run `node replay.mjs`. | 2,960 literal rows, 3,022 covered raw equations and exactly one covered halt. Changing the first write is rejected. [Source and scope](z/NOTES.md) |
| V07 | From the packet's `axcount` directory, run `python -B audit-182-source.py` and `python -B check-phases-and-marker.py`. | Reconstructed the ten emitted rows; matched all 3,397 source leaves and signed successors up to the permutation; checked all stored clocks for NF173 and AxCount182 and the six-command marker. [Source receipt](axcount/physical-source-binding.json) · [Marker receipt](axcount/phase-and-marker-receipt.json) |
| V08 | Follow the [NF173 source replay](nf/supplement/REPLAY.md) with the two pinned predecessor archives. | The NF177-to-NF173 comparison identifies the deleted scratch transfer and duplicate push. The NF181 comparison checks 2,430 suffix leaves. The symbolic replay of 516 contracts recovers seven rows in order, with no unresolved projection. The full-history extraction also uses the published boot and all-natural phase contracts. |
| V09 | From the author's archived C₀ checkpoint, run `python3 -B replay.py --output-root <new directory>` on Linux and `python -B -X utf8 replay.py --direct-only --output-root <another new directory>` for the direct variant. | The full replay verified all 4,115 manifest files and regenerated the primary construction. Blank initialization took 65,181 steps for the primary and 65,209 for the direct variant. The full Windows attempt encountered a path-quoting error; the unmodified Linux run passed. The [receipt](c0/REPLAY.json) records the checkpoint hash and checker versions. |

The ZF/ZFC paper checks the four gate-padding cases against the pinned source rather than claiming a fresh end-to-end Lean build of Chang's proof. Other inherited kernel receipts and published all-natural contracts are identified in the [proof inventory](EVIDENCE.md). These resource and syntax arguments are required to pass from a finite computation to the quantified SEFA theorem.

## Version 2.0 checks

| ID | Procedure | Assertion tested |
|---|---|---|
| V10 | Follow the [Q reproduction instructions](q/README.md). | The nine-cell quotient preserves write, direction and mapped successor on each admitted control/window pair. Both exterior bits are included. Check the phase seeds, halt image, literal table, and corrupted inputs. |
| V11 | Follow the [EFA reproduction instructions](efa/README.md). | Bind the ordinary checker, stack code, layout permutations and feasible physical transitions to the literal 1,732-state table. The certificate rejects corrupt transition and quotient inputs. |
| V12 | Run V01 and V02 at the tagged checkout, then compare V01 with the checked-in table bindings. | Twelve literal tables, thirteen active TeX/PDF pairs, and exact file coverage by the packet manifest. Additional PDFs used as historical sources are identified by the individual paper inventories. |

The recorded V03–V09 runs apply to the v1.0 inputs at commit `d8b282e25543c11af10296749d58edf0b1ea3eb0`. Their scope and historical failures are preserved. Version 2.0 adds new receipts for Q and EFA. Hashes in the collection bind the exact documents and evidence to the release tree.

The [edition 2 replay receipt](review/edition-2-replay.json) records the coordinator's isolated complete Q replay, selected EFA reproduction and corruption checks, and PDF page counts for all thirteen current papers.
