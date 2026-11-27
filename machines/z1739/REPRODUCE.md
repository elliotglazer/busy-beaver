# Reproduce the Z1739 packet

Node v24.22.3 is the only runtime dependency of the proof-search generation and checks. Run the following from this directory, with the supplied frozen/ tree present.

```sh
node build-release.mjs
node semantic.mjs
node physical.mjs
node mask-compare.mjs
node negative.mjs
node assemble.mjs
```

The selected object is z1739.tm, SHA-256 a9719f8ac8610823312d968a29fcd5e55746cf2ab5b833d3c0a05b3537fe6fbd. Its state map pool-certificate.json hashes to 17d665dd095095c6270d1a739baf4ee0b0934999211f728fb4d8607bd8c81846. The two mask reconstructions agree with SHA-256 309dcdd59f74f968fbdebea7252b5dfa035f608361ee35f387551779b5d35e37. Both use one byte per raw read row. The separate finite outputs are release-receipt.json, semantic-receipt.json, physical-receipt.json and mask-comparison.json.

Run node research.mjs in a working copy for the bounded phrase search. It reproduces trials/z-trials.json across 101 encodings and 27 complete folds. The other trial receipts record the separate-stack control and raw-ground-subtree comparator.

Rebuild the paper with a standard LaTeX installation or `tectonic --only-cached --outdir OUTPUT z1739.tex` with a populated Tectonic cache. The archived PDF was built with Tectonic 0.17.0+20260731. It has eleven US-letter pages. The assembled TeX embeds the full ordinary and physical proof, 46 clauses and concrete prefix and typed constructor tables. A PDF rebuild can change timestamps; compare generated source, table, map, program, ROM and check outcomes for exact computational reproduction.
