# ZF study, 19 November 2026

The manifest contains conversation 001–012 and commentary 001–017. I scanned all 29 parts in chronological order within each series, processing slices of at most 3,600 characters and extracting historical milestones. The extracted notes cover K252 and contraction, K231/230 and Rocq, the independent classical PA proof-existence result, the unfinished K215 direct MM0 certificate, the later K214/EFA303/PRA243 endpoints, the Q195 ground-consistency issue, NF192 under its manuscript assumption, and the present three-theory campaign. This was a program-assisted scan with selected passages read closely.

The ZF baseline pins jamesyc/BusyBeaver at 8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0. NF192 pins wlad-svennik/notes at db5dacec3ed10d9e9fd8e341cc936c8ba6e3931c and Counting197 at 43ba3de7c0ffde7206f8783a313c2e52dd7a7292. The ZF-internal comparison uses the intermediate Craig-padded first-order theory U and countable Henkin structures. Set satisfaction and uniform formula induction matter for replacement with parameters. The older PA comparison is a different obligation.

I inspected SearchCommands.lean, the original literal source paths, the two MP/return mutators, the conditional and fallthrough reports and the scheduler/proof-word account. Direct return deletion loses both gate and MP outputs and halts during boot. Push-return207 preserves them and starts at counter 2. Removing only successful MP's zero push leaves 207. Its absence changes the compiler's required padding. Replacing the restoring D-to-T copy by a destructive transfer costs 208. The 218-state membership trial halted at step 42.

Next experiment: audit distributing the shared output-preservation action to the terminal AX branch and the successful MP branch. Compute which leaves and internal states can be reused, including the exact relative break when AX bypasses MP. Count literal reachable states for explicit rewiring before drawing conclusions. A promising count still requires arbitrary-register source and interior checks, exact blank startup and enumeration fairness.

## Coverage ledger

The first pass indexed the whole of each manifest-listed file in 3,600-character slices. The second pass grouped text by message, reviewed the user steering and results by ordinal, and inspected the corrections concerning ordinary consistency, model-theory and runtime. The table counts message blocks and windows, not a fresh verification of historical claims. Conversation 012 and the ZF source proofs shared above received close reading. Repetitive logistical messages were condensed.

| Part | Message blocks | Windows |
|---|---:|---:|
| conversation-001.txt | 20 | 13 |
| conversation-002.txt | 39 | 13 |
| conversation-003.txt | 72 | 13 |
| conversation-004.txt | 82 | 13 |
| conversation-005.txt | 66 | 13 |
| conversation-006.txt | 83 | 13 |
| conversation-007.txt | 74 | 13 |
| conversation-008.txt | 76 | 13 |
| conversation-009.txt | 14 | 12 |
| conversation-010.txt | 12 | 11 |
| conversation-011.txt | 32 | 13 |
| conversation-012.txt | 6 | 5 |
| commentary-001.txt | 104 | 13 |
| commentary-002.txt | 112 | 13 |
| commentary-003.txt | 132 | 13 |
| commentary-004.txt | 125 | 13 |
| commentary-005.txt | 121 | 13 |
| commentary-006.txt | 127 | 13 |
| commentary-007.txt | 136 | 13 |
| commentary-008.txt | 124 | 13 |
| commentary-009.txt | 125 | 13 |
| commentary-010.txt | 138 | 13 |
| commentary-011.txt | 129 | 13 |
| commentary-012.txt | 115 | 13 |
| commentary-013.txt | 133 | 13 |
| commentary-014.txt | 133 | 13 |
| commentary-015.txt | 128 | 13 |
| commentary-016.txt | 122 | 13 |
| commentary-017.txt | 19 | 2 |

## Changes of objective and technical corrections

The initial 252/243/241 family used CP + GIC + IR and a compressed container/collection interpretation. Theory K changed the theory searched by the machine. Equality elimination (419 vs 298) and the 253-state Separation/closure implementation both illustrate the cost of a formula-level improvement in the literal machine. The K230 result splits into an empty-global-axiom external Rocq result and a classical PA-proof-existence result. The latter treats nonstandard PA models via internal coding and completeness; it yields no explicit PA derivation. K218 then primary K215 introduced the dominated-rho8 comparison. Direct MM0 work corrected a gap between a schematic sequent and arithmetic uniformity of its generator. K215 certificate work remained unfinished through the cloud episodes.

K214, EFA303 and PRA243 are superseded for the present thresholds. Their eight specified Lean endpoints remained incomplete despite many successful component audits. The BB196 three-statement result for Q+IΔ0+Ω1 was completed. Literal Q195 passed runtime checks but the weak base proves its ground-search nonhalting. Q218's ordinary proof transfer and conditional unprovability are weaker than the current biconditional. The NF192 PA transfer under the manuscript stipulation uses finite interpretations, Hailperin's presentation and the Π₂ conservativity argument; the ordinary Consistency calibration differs from an inherited Busy Beaver bound. The subtle-cardinal 493 generator leaves operands and emits v1∈v0; its issue is substantive. Counting197 removes a return and compensates an extra stack pop. Reports of a finite checked compiler must distinguish the source target code 3 from an ordinary consistency theorem.

In the November campaign the user explicitly chose ZF itself for internalization, PA itself for PA, and B=IΔ0+Ω1 for Q. For Q, the 25,629-bit program and dense history obstruction depend on the selected coding and prove neither a literal threshold nor an all-machine impossibility. For ZF, direct fallthrough fails at 44,441; the membership observer trial halts at 42; conditional Shift source checks missed whole startup and cache effects. The pinned push-return207 survives these checks. The first new split trial and two fresh guard countermodels are in REPORT.md and GATE-GUARDS.md.
