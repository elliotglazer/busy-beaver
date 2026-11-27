# Z1739 findings

| ID | Issue and affected object | Resolution |
|---|---|---|
| F16 | A distinct parameter stack for every metavariable duplicated parse and splice code. | Z1739 stores the six or fewer fields in one pool. The selected VM has 111 instructions and eleven stacks. Distances count from the most recently prepended field. |
| F17 | Copying a middle field might restore its own bits while leaving a preceding field damaged. | The proof tracks the entire traversed prefix A, the field y, and suffix B simultaneously. After both transfers the stash restores the exact original pool AyB and expected gains exactly y. The author checked all 46 rule records and entire pool postconditions on six field vectors per rule. |
| F18 | Distinct execution and skip tries could split one record at different positions. | Both follow the same fixed prefix tree; every skip leaf returns to the skip root except E. The independently decoded primitive operations agree byte for byte with the required head, premises and parse count for all 46 records. |
| F19 | Bounded tests could accidentally stand in for nonstandard proof or tape lengths. | The manuscript proves the all-field and all-frame lemmas by primitive recursive scans. The trial bound counts all scanned/restored fields, not a representative field size. The 276 postconditions and negative cases are diagnostic evidence only. |
| F20 | A decoder, relocation or partial quotient might introduce a false blank halt. | Every valid raw action projects with identical output and move. The independent row reconstruction matches all 4,232 mask positions and checks one covered halt edge. A mutated literal write fails the specific projection equation. The synthetic toy actually reaches halt from blank. |
| F21 | Compressing more ROM bits might increase total machine size. | Separate-stack 64-macro trials used 4,140 ROM bits but 457 VM instructions before the physical backend. In the pooled design, six macros lost to zero macros at width14. The unreviewed extra raw-subtree instruction produced a count of 1,753; no semantic claim for that table is included in this release. |

Prior findings on ordinary Z, typed symbols, rectangle coding, exact source-to-tape simulation and scope of code checks are incorporated in the full manuscript. The original Z9677 and Z2364 files and their review receipts remain at their historical hashes.


F22. The five-push phrase 00101 occurs 130 times. Parsing independently recovers every original primitive operation. In skip mode one phrase is consumed exactly once; in execution mode its five pushes reproduce the same expected prefix. The selected code has no raw-tree leaf.

F23. A 1,753-state raw-ground-subtree comparator passed all 46 semantic record checks, 552 invalid controls, and an independent literal-mask check. Since the single-phrase machine is smaller, the main theorem uses that construction. Optimization stopped when this bounded study concluded.
