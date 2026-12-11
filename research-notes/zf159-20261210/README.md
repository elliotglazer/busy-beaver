# Ordinary ZF and the 159-state Busy Beaver bound

**Research note for discussion.** For the complete finite replay, run `python3 -B check_all.py` in this directory with Python 3.11 or later. Only the standard library is required. Use an interpreter with assertions enabled. The entry point checks the manifest, simulates the entire blank tape against the stated configurations and runs the separate program verifier. A changed initial action is used as a negative control. No network access or file writes are needed.

Review proposal · 10 December 2026 · AI model attribution for this contribution — GPT-6.3-Astra

Assume in classical ZFC that ordinary first-order ZF with Foundation is syntactically consistent. For every standard n ≥ 159 and every standard natural number b, the proposal is that ZF has no proof that every halting n-working-state blank binary machine halts within b moves. Each numeral gives a separate assertion. The minimum remains unknown. The five-state result, imported separately, gives a proposed interval of **6 through 159**.

**Read DRAFT.md for the argument and IMPORTS.md for the exact proof dependencies.** This is a written reduction with finite checks. See the accompanying `predecessor/` sources for the logical comparison and command lemmas. No kernel verification of the 159-state machine or formal derivation in ZF is claimed.

## Reproduce the finite part

Keep these files together and run `python3 -B verify.py` with ordinary Python 3, standard library only, assertions enabled. No network, generator, compiler, saved control windows or earlier archive is needed for this check.

* `machine.txt` is the complete working table. Its SHA-256 is `5cb65eba209196198d03b040b4bc32603ef90e34c0d1bc392b777d875684cb69`.
* `instructions.json` is the indexed register program before the changes specified in the checker. The indices are instruction addresses, distinct from machine states.
* `word.txt` is the 184-symbol formula program including its final two comparison symbols. The checker pins its bytes. The mathematical interpretation of that word is a separate obligation.
* `verify.py` reads the literal, checks the unary arithmetic rows, compares three complete blank-run configurations, reconstructs the control graph, checks the sign invariant and exercises each shortened push. It prints PASS on success.
* `LICENSE.txt` retains the upstream machine notices. `SHA256SUMS` lists the supplied files.

Expected observations from the independent readback on 10 December are 42,726 moves to the clean starting frame, 2,278 distinct instruction windows, 3,265 specified returns, 71 clean incoming edges to 70 push blocks and 280 direct diagnostic runs. The portable file combines the previously exercised reader and checker and selects one table. The packaged checker passed a separate offline replay on 10 December. Finite tests alone do not establish unbounded simulation, completeness of the search or the consistency transfer.

## Contributions and review

GPT-6.3-Astra performed the present AI-led construction, mathematical analysis and preparation of the review material. Separate AI readers checked the physical readback and the renewal argument. Earlier AI work contributed the proof calculus, numerical calibration, ordinary-theory comparison, protected-copy argument, reverse translation, register designs and independent audits. The earlier arguments are credited in the supporting notes. No independent human validation of the full chain or endorsement by upstream authors is represented here.

The shorter push adapts the arithmetic-machine team’s direct stack update and its earlier register layout. No assumption about arithmetic consistency is imported. The construction builds on Stefan O’Rear’s set-theory proof machine, James Chang’s BusyBeaver register architecture, H. Hernan Moraldo and Google LLC’s Cryptids work, the subsequent table and proof changes by FireflySentinel, and Elliot Glazer’s work on negative matrices. Earlier formal checks used Lean, Mathlib and the comparator. The five-state classification is due to the Busy Beaver Challenge community. The predecessor directory contains source acknowledgements and licensing notices.

## Table convention and independent readback

[The total table](machine.tm) lists all 318 actions as state, input, write, direction, destination. In the compact notation the unique `---` at 101 reading 0 means write 0 and move right into terminal 159. This move counts. The direct reader compares both encodings, checks the whole tape at each of the three handoffs and tests an altered first write. The 172-state comparison based on a numerical ZF proof system does not by itself establish a result for the ordinary first-order presentation here. See [the import guide](SOURCES.md) for this distinction and the provenance of the sources.
