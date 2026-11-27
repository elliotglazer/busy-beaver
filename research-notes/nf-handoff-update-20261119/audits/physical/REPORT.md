# Physical replay of the supplied pure NF machines

Both original verify.py programs ran unchanged with Python UTF-8 mode. They matched every transition against the Lean instruction function, the literal bytes against the table file, and each packed register instruction against the source. NF187 additionally checked all retained instructions across the 265-instruction cut from the J-point 192 source. The Windows locale alone misdecoded the mathematical brackets in Lean source and produced a misleading incomplete-table exception. Python -X utf8 -B resolves it without editing the packages.

| Machine | Reachable working states | Source addresses | Independent full-frame cases | Independent literal steps | Blank first AX | Blank safe gap 55 |
|---|---:|---:|---:|---:|---:|---:|
| NF185 | 185 | 2,959 | 71,016 | 44,457,703 | 17,201 | 59,905 |
| NF187 | 187 | 3,086 | 74,064 | 44,647,851 | 16,845 | 58,331 |
| Earlier independently constructed NF189 | 189 | 3,088 | 74,112 | 49,256,543 | 16,817 | 57,607 |

Here independent.py uses the literal tape simulator written before this handoff. It checks the complete tape, head and state on each instruction return, including 11 halting fixtures per machine. Each first AX is PC40 and each safe boundary is PC118. After those exact blank checkpoints, a further 300 complete source returns agreed for each machine. The independent phase deck passed 7,162 cases for NF185 and 7,475 for NF187. Exhausting reachable cold control from PC118, stopping at the first increment of R0, visited 2,952 and 3,079 PCs respectively with no decrement of the exceptional signed R0.

NF187 and the supplied nine-row NF188 have identical source addresses, normalized instructions and decrement halt flags. Their one-state difference is physical. Compared with earlier NF189, NF187 has two fewer instructions as well as two fewer states, but uses a different calculus implementation. C188ChartRows defines the positive tester with tester head 1, the negative tester with return code 0 and the abstraction head with code 4. Directly attributing the two-state change to deletion of NF189's temporary increment/decrement would be incorrect.

NF185 has 127 fewer instructions than NF187 and 129 fewer than earlier NF189. Its partial equality test and its abstraction head implement an eight-row calculus. The package gives a conditional incomparability theorem for the full deductive closures of the eight- and nine-row calculi, alongside their common NF-inconsistency endpoint. The physical descent starts at a separate eight-row 188-state layout. Running descent/replay.py reproduced every table hash. Eleven edits removed purenew:5, 22 removed d:105 and 30 removed fresh:3. Its intermediate 187-state table (45ee485f...) differs from the nine-row NF187 (66c537bb...).

The original 48-fixture receipts report 142,032 frames / 86,806,365 steps for NF185 and 148,128 / 87,073,703 for NF187. Those numbers are supplied receipts. The independent 24-fixture runs above use distinct seeded inputs. No Lean build was run in this audit. The finite physical tests and exact blank checkpoints apply to the pinned machines; the package's Lean endpoint covers unbounded execution. Complete hashes and machine-readable counts are in independent-185.json, independent-187.json and phase-and-layout.json.
