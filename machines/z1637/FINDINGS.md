# Findings ledger

| Experiment | Outcome |
|---|---|
| Direct compiled Z proof search | 507,684 working states before ROM sharing. The same ordinary calculus underlies the archived Z9677, Z2364 and Z1739 machines. |
| Replace Z1739's initializer while keeping its 111-instruction VM | Widths 7, 8, 6, 9 and 5 gave 1,643, 1,657, 1,774, 1,741 and 1,958 states. The 1,643-state blank initialization took 61,562,232 physical steps. |
| Retain pool suffixes, postpone cursor cleanup and share unary distance decoding | The winning zero-phrase VM has 95 instructions, a 5,862-bit rule image, seven scratch address bits and eleven stacks. |
| Complete bounded grid | Nine phrase counts, both splice modes, two lowest raw-count printer widths per body and both fold orders. The 36 entries and 72 fold outcomes are in pool-prices.json. |
| Final literal reduction | Dense width 8 and reverse fold give 1,637 states. The other fold gives 1,645. Width 7 at zero phrases has one fewer raw label and finishes at 1,644. |
| Cost of the smaller table | Startup now needs 69,379,705 actual transitions. The forward and reverse bounds include this constant. The rule language and ordinary consistency predicate are shared with earlier versions. |
| Negative controls | Three altered header/graft rows and the first changed write of the final literal fail the targeted checks. A toy rectangular witness is accepted, its twelve single-bit corruptions fail, and invalid duration-zero and oversize witnesses fail. |
