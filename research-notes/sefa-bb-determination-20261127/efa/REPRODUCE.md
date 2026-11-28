# Reproduce the packet

Compile EFA1732.tex twice with pdfLaTeX. The source contains its clause list and implementation chapters inline. Only standard TeX packages are required. The distributed rendering has 29 A4 pages. SHA256SUMS.txt pins every distributed input and output other than itself.

Run the following from machine/ in PowerShell with Node.js available, in a writable copy if preserving original file timestamps matters.

```powershell
node pick-hill.mjs
node reproduce-hill.mjs
$env:LAYOUT = '251'
node check-hill.mjs
node check-hill.mjs --bad-write
node check-hill.mjs --bad-map
node semantic.mjs
```

The first two commands select the lowest-numbered tie from the pinned 120 adjacent transpositions at seed 32 and reproduce winner bytes and the complete map. The table has 1,732 states, the map SHA is 6b8ccb0e3b66cee54ab9685c45d389a1c1264c3a7bce048f41802c540efe0023 and the trial log SHA is 4c85782e76644c855064852630c9579b4f1ec906e2a7b8f9732965bc153a286d. check-hill reports 3530 checked, one halting row, 121 addresses and swaps [25,51]. The next two commands must exit nonzero with “congruence 0” and “image bounds 0”. The semantic replay checks 366 valid record cases, 732 malformed or truncated cases, 180 pool checks, 24 parses, 30 resets, 20 bootstraps, and ten ordinary-proof fixture families, including wrong-goal and truncation negatives. These were run on this copy. The raw search previously compared 120 layouts, and that full search was not rerun for assembly.

For the parent use a fresh copy of machines/efa1734 from the revision in DEPENDENCIES.md with LAYOUT unset, then run node verify.mjs, node check1734.mjs and node semantic.mjs. All three were run for this packet. Both reproductions checked the 106149059-step startup. The full source proof transformations are mathematical inductions in the paper. Finite fixtures exercise representative instances.
