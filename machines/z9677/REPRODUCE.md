# Reproduce the Z9677 packet

From this directory run `node build.mjs`. All dependencies for the mathematical generator and independent computation checks are standard Node modules. The command regenerates the plain table, the full packed baseline, rules.json and receipt.json. The table uses five fields per row, in state and read-symbol order: current state, input, output, direction and successor. The baseline archive decompresses to two 32-bit little-endian actions per working state with the encoding in INVENTORY.md.

Run `pdflatex -interaction=nonstopmode -halt-on-error z9677.tex` twice to rebuild the manuscript. No network access, Lean build or external theorem database is needed. Manifest hashes bind the pinned artifacts. A rebuilt PDF may have a different creation time. Hash equality of the regenerated literal tables and all checking outcomes is the reproduction criterion.

The generator and computational checks were run with Node v24.22.3. The main table has SHA-256 022b88b33f6b0020f0d42e1a325cb58b5792dadd03015f3efab30a676ffdb7dd.

The archived PDF was built with Tectonic 0.17.0+20260731. The command was `tectonic --only-cached --outdir OUTPUT z9677.tex` with TECTONIC_CACHE_DIR pointing to the workspace's populated tex-cache. It produced nine US-letter pages with no overfull boxes. Poppler rasterization and visual review covered all nine. Tectonic reports a system fontconfig notice, and the document uses the cached Latin Modern fonts.

SHA256SUMS.txt covers every packet file except itself. To check a clean regeneration, copy the seven .mjs files into an empty directory, run `node build.mjs` there and compare z9677.tm, z-baseline.tm32.gz, receipt.json and rules.json with their manifest entries. Node's compression implementation can matter for the archive bytes. The separately reported uncompressed hash identifies its mathematical contents.
