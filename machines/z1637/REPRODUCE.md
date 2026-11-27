# Reproduction

Use Node.js 24 and a current pdfLaTeX installation with AMS, geometry and Latin Modern. For the author build, Node was 24.22.3 and MiKTeX pdfTeX was 1.40.27. No npm packages or network connection are needed.

From the packet directory verify the signed-off file set and rebuild the fixed machine using a fresh directory outside the packet. The last argument below is a new scratch directory. The tool refuses a nonempty directory. The run takes tens of seconds to a few minutes depending on hardware.

```text
node verify-release.mjs
node verify-release.mjs --replay ../z1637-replay
```

The replay copies only the source dependencies, then invokes the four commands below. The release verifier compares thirteen output files byte for byte against the manifest-bound originals. The fixed build emits typed named-to-flat rule data, ROM records and bits, all 95 instructions, the full table, partial map, mask and startup receipt. The two subsequent verifiers bind source semantics and physical output independently. The last command exercises deliberate corruptions and a small packed rectangular history.

```text
node build.mjs
node pool-semantic.mjs
node pool-independent.mjs
node controls.mjs
```

To reproduce the 36-entry comparison grid, run the following in the separate replay directory. Its inputs are already present there. It writes pool-prices.json and reproduces the winning literal table, map and mask. Compare its pool-prices.json hash with SHA256SUMS.txt.

```text
node pool-experiment.mjs
```

To rebuild the paper, create a separate local PDF work directory and run pdfLaTeX with that directory as its output directory. The entire manuscript, including all clause and proof appendices, is one TeX source. PDF byte hashes can vary with TeX versions, creation timestamps and job paths. The attached PDF is the inspected author rendering.

```text
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../z1637-pdf-work z1637.tex
```
