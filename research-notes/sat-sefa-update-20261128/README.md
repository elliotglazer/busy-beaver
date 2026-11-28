# Ordinary SEFA in 308 working states

[sefa308.tm](sefa308.tm) has 616 binary transitions. It starts in state 0 on a blank tape and halts in state 308. Its SHA-256 is `e2683197629e43d1ad693fe433ede4af27d85c1715b1fbf64b695b01de0b1616`.

The machine searches for an ordinary SEFA refutation using the 21-schema proof calculus of [SEFA360](../../machines/sefa360/TRANSFER.md). The source audit checks all 21 emitted schema heads and their selection words. The separately checked ordinary calculus comparison is in the [SEFA322 certificate](../../machines/sefa322/qh-certificate/). The identification of nonhalting with ordinary consistency and the resulting Busy Beaver unprovability statement retain the paper-proof status of those transfers.

The raw allocation reaches the certified register frame after 128,704 blank-tape steps with head −2. The quotient reaches the same frame in state 75. Across 6,943 instructions, 8,804 symbolic cases check both decrement outcomes, register effects, and control flow. The projection checks 622 raw transition rows and takes all 313 used raw controls onto 308 working states. A second checker reconstructs the affine durations of the raw steps. The maxima agree with SEFA360, so its elementary physical-time estimate applies to the projected run. [Replay receipt](verified.json) · [Clock calibration](calibration.json)

From this directory run `python -B reproduce.py` using the Python standard library and the other files in this repository. The script checks the manifest, repeats the source disassembly, blank and symbolic replay, all affine clocks, and the fixed-layout quotient bound. It also flips the initial write and checks that the verifier rejects it. It writes its generated files in a temporary directory.

The backward distinguishability check gives 308 as the minimum for the supplied raw table and row mask. The search receipts record separate tests on an alternate layout, three-control startup programs, and paired local redirections. The startup tests have a 160,000-step cutoff. These results leave global minimality open. [Quotient bound](lower-bound.json) · [Search receipts](search-evidence/)
