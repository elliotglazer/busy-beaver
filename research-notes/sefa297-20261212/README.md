# SEFA in 297 states

[Two-symbol transition table](machine.tm) with 297 working states and a single halting transition. State 0 starts on the two-way blank tape and 297 halts. The [receipt](receipt.json) pins the table, including its line endings.

The donor is the [305-state argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/sefa305/readme-proof.md). This reduction retains its 20 schema heads, arbitrary input parameters, guard proofs and proof-search order. It changes the binary addresses used to print the heads. I optimized a dictionary of repeated instruction strings by simulated annealing, then reassociated binary concatenations subject to the decoder's bounds on consecutive zeros. Each direct binary fork copies the read bit and advances right. The 154 new forks replace 162 former states, with 143 states retained. The dictionary is discovery data. The proof uses the explicit tables.

## Transfer

Compare the old and new lists by ordinal position. There are 6,753 instructions. All opcodes and operands agree. Both ways of resolving the structured control flow give precisely the old successor indices, including both branches of every decrement. The checked source is therefore the same register machine under this correspondence. The changed addresses have no use as arithmetic data.

The blank start reaches the register frame at instruction 50 after 128,704 steps. The 45 protected bank rows agree with the register routines. For each instruction and each applicable zero test, the checker starts with the binary address, symbolic padding of length 64 minus the address length plus an arbitrary nonnegative parameter, the separator and an abstract unary register bank. Two simulators step in agreement. Scans over variable runs and calls into the protected bank are treated by the predecessor's contracts. In all 8,566 cases they return to the corresponding successor with the prescribed file effect and padding adjustment, or reach halt at the halt instruction. Each dispatch has positive finite duration. The coordinatewise affine upper bounds are unchanged. Relabeling native states in increasing order after putting 74 first gives the dense table exactly.

Thus induction on the number of completed dispatches identifies the two searches at every register boundary. To extract a raw proof from a halting history, count at most as many positive-duration dispatches as there are tape steps, and copy their ordinal indices. EFA verifies this bounded traversal and the predecessor's elementary proof printer. Conversely SEFA runs the predecessor's refutation compiler and enumeration bound on the identical register program. The old affine majorant still bounds the new realization, so this yields a halting history in SEFA. Consequently SEFA proves that the new table halts iff ordinary SEFA is inconsistent. In EFA plus ordinary Con(SEFA), the first direction supplies nonhalting. Any SEFA proof of a numeral value for BB(297) would combine with the verifiable finite prefix through that value to prove nonhalting inside SEFA. The second direction then gives an SEFA proof of its consistency, contradicting formalized second incompleteness. This gives the uniform exclusion of every numeral value. The arithmetic translations retain the donor's paper-proof status.

## Replay

From this directory run Python 3 with the following arguments, substituting the root of the cited checkout for REPO.

    python -B verify.py . REPO/research-notes/k215-optimization/lanes donor305.json

The checker uses the standard library and the three archived Python modules under that directory. It also reads the startup frame and protected bank specifications there. The explicit native state table and its dense relabeling are checked together.

