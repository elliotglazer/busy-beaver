# Reproduction

Use Node.js 24 (author run 24.22.3). All JavaScript imports are local. There are no npm packages. Run the first command in this packet to verify its exact file set. The second copies only generator and checker inputs to a new empty directory outside the packet and rebuilds the fixed machine.

```text
node verify-release.mjs
node verify-release.mjs --replay ../z1618-replay
```

The second command invokes the five programs below and compares fourteen products byte for byte. build.mjs constructs the selected machine directly with orientation 4, width 8 and the 46 original clauses. semantic.mjs reconstructs the source operation lists and tests complete VM effects. physical.mjs simulates the literal startup and compiler windows with signed coordinates. controls.mjs challenges the header, literal and rectangle predicates. codebook.mjs checks every old/new operand and codeword position, including a negative control.

```text
node build.mjs
node semantic.mjs
node physical.mjs
node controls.mjs
node codebook.mjs
```

To regenerate the full bounded comparison, run the next command in the separate replay directory. Compare search-receipt.json and the winning table/map/mask to their packet files.

```text
node search.mjs
```

z1618.tex contains the entire ordinary-Z/PRA manuscript and all clauses. To regenerate the PDF, create a separate output directory and compile with pdfLaTeX (author tool MiKTeX 25.3, pdfTeX 1.40.27). The complete author-rendered PDF is manifest-bound. Local PDF bytes may differ with creation time, fonts and TeX environment.

```text
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../z1618-pdf-work z1618.tex
```
