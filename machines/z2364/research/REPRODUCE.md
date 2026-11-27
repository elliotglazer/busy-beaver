# Reproduce version 2.0

Use Node v24.22.3 with this directory immediately inside a clean copy of the Z9677 v1.0 input directory. The frozen parent modules rules.mjs, program.mjs, stored.mjs, table.mjs and verify.mjs are directly imported. The frozen z9677.tex is the manuscript assembly input. Their hashes are in the parent SHA256SUMS.txt. No registry packages, downloads or external computations are used.

1. Run `node build-header.mjs` and `node build-header.mjs --decode`. These produce the 3,096- and 2,700-state literal tables and their finite-check receipts.
2. Run `node build-partial.mjs`. It generates z2364.tm, the certificate and its receipt. The generator also builds an independently specified one-clause diagnostic and executes it from a blank tape.
3. Run `node check-partial.mjs`. The output must report 4,760 checked equations, one covered halt row, 2,364 classes and rejection of the corrupted literal write.
4. Run `node assemble.mjs`. The result z2364.tex contains the complete manuscript. A populated Tectonic 0.17.0+20260731 cache permits `tectonic --only-cached --outdir OUTPUT z2364.tex`. The archived manuscript has 12 US-letter pages.

SHA256SUMS.txt identifies the staged document, its data and all scripts. Regeneration of the transition tables, map, receipts and manuscript source must reproduce their bytes. PDF metadata can differ between typesetting runs. The root coordinator handles the private tag; this directory contains no public posting or external communication.
