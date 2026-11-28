# Reproducing the manuscript and finite checks

Run from the repository root. Node.js uses only its standard library.

```sh
node research-notes/pointed-adjunction-20261128/verify.cjs
node research-notes/bb191-independence-20261128/pa/191-register-check.cjs
```

The physical verifier regenerates the 191-state table with SHA-256 `42877eb6cbc27d48a66cb11cab2166ed55d8975360398c72795f3f028f8bb224`. The second command checks the modified source and reports 3,966 rows, 274 AX macro operations, nine saved heads, 85 symbolic expression nodes and five rejected mutations.

The complete manuscript is in `bb191.tex`. To rebuild it with Tectonic and its standard bundle, use the following command from the repository root.

```sh
SOURCE_DATE_EPOCH=1795824000 tectonic research-notes/bb191-independence-20261128/bb191.tex
```

The checked PDF was built with Tectonic 0.17.0+20260731, bundle v33 and Latin Modern Type 1 fonts. For a partial offline cache, supply the path to the installed Latin Modern Type 1 fonts using Tectonic's `-Z search-path=...` option. The PDF has 12 US Letter pages. Its SHA-256 is `5b8dc491a28186ec6b220d75c5fa2a2162060d298c5ba1c7c4c199e4664626c0`. The executable checks establish the finite machine and register comparisons. The arithmetical claims are paper proofs.

To inspect the display or render the manuscript with Poppler, run `pdfinfo bb191.pdf` and `pdftoppm -r 100 -png bb191.pdf page` in this directory.
