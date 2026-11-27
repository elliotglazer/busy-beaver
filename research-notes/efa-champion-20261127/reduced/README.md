# EFA2779: reduced ordinary-consistency machine

This directory is separate from the frozen EFA9840 baseline. The best checked output here is `efa2779.tm`: 2,779 working states, start 0, terminal 2779, a two-way all-zero tape, and initial head at 0. Each transition writes one bit and moves one physical cell. There are 5,558 rows and every state is graph reachable.

Table SHA256: `5a847cdc3a36117855fbcdc6a4c0ae6aa8c88b387cc230d8b52438b1bfdfe0a1`.
Projection certificate SHA256: `b8a19de3a3c54727dae1f1542263f64401b7c351d5e286e1ab41b74991346157`.

`efa2779.tex` / `efa2779.pdf` give the author paper argument that EFA proves nonhalting equivalent to ordinary Con(EFA1), using the exact binary-power first-order presentation and full literal tape histories fixed in the baseline. EFA1's 61-clause grammar, 188-instruction VM, 13 stacks and 10,937-bit ROM are unchanged. Only the physical compiler changes. The paper pins the corrected baseline manuscript and exact physical spec bytes; no LF-canonical digest is presented as a physical hash.

The shared engine uses an 8-bit scratch address and a finite group decoder. Full-table quotienting gives the 3,179-state intermediate `efa3179.tm`. Complete invariant coverage on the raw loaded 3,276-state machine then yields the 2,779-state projection. The independent checker verifies all 5,565 retained row equations, all 2,779 projected classes and one covered halt row. Forward/reverse fold orders produce 2,779/2,781 states; exact full-table bisimulation finds no further merge in the selected output.

From the parent EFA lane directory:

```text
node reduced/build-header.mjs --decode
node reduced/build-partial.mjs
node reduced/check-partial.mjs
node reduced/check-final-quotient.mjs
```

The first build also checks 940 full-file instruction fixtures, 1,600 exhaustive binary windows, 48,128 complete emission windows, 564 return windows, 668 graft rows and the complete 1,946,757-step blank initializer. The partial coverage restricts returns to 352 valid outcomes and 912 complete core windows, plus exact startup/boot. Three glue corruptions and a changed projected output bit are rejected. An actual synthetic source with an immediately provable goal accepts from blank in 29,545 literal transitions under both physical designs.

`HEADER-PROOF.md` and `PARTIAL-PROOF.md` are prominently labeled donor references with Z-specific examples. They do not assert EFA counts. The EFA-specific paper contains the actual 3276→2779 computation and the EFA elementary witness bounds. `efa3179.tex/pdf` and the 3,546-state carried-group table are retained as research intermediates. The EFA9840 baseline remains unchanged, and the historical EFA303 internal calibration remains open.

Paper proof status: author argument, no Lean and no full implemented Hilbert proof-printer. The root is independently reviewing the artifact; the Z agent independently reconstructed all 5,565 covered rows and full masks without calling `cover` or `foldPartial`, and found no mathematical fault. Publication and any final accepted tag belong to root. `write2779.py` is a retained historical editing script, not a reproducibility command.