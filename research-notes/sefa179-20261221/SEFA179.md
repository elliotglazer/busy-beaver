# SEFA179 comparator and arithmetic audit

The 179-state table passes the literal checks below. I found no new gap in applying the thirteen-row SEFA181 proof to this table. The unbounded conclusions use the mathematical arguments in that paper and the register-controller proof, with the substitutions below. The checker verifies finite data.

## Reproduce

Run `python -B -I -S check_sefa179.py` with Python 3.10 or later. The checker needs only machine.tm, word.txt, selected.layout and replay.json. It normalizes CRLF to LF in memory and compares their hashes, reconstructs the equations, decodes the layout, rebuilds all transitions, runs both window analyses and compares every replay field. The script embeds the Fusion template from [Gutin's source](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/engine/template130.tm). Five deliberate transition changes are rejected by the mask analysis without checking their hashes.

The new machine has SHA-256 `c8669c0ba927eaa5c3bdff6e9db90924578e5a8737103e6ccdb5926d2e4ff062`. The word hash `4aa0930fe8c118d927fd5c4303f92d21cd53217a50f4b6f1c4fcaaa535b9989d` is identical for SEFA181, SEFA180 and SEFA179. All thirteen postfix words, 238 letters, agree with the equations in §2 of [the December 20 paper](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/Scaled.pdf). Use its guards \(c>0\) and, on row 13 only, \(a>0\).

## Sharing the comparator

The layout SHA-256 is `8fce82639b4d200dcb53e4c46cf0183698a46ca4f95c8c13544e339751d0afb4`. The retained template has 93 states. The new layout contains 86 decoder states and uses decoder index 68 for comparison. This index is physical state 155. Edge \(137=2\cdot68+1\) changes from 2 to \(-30\), meaning a right move to physical state 98. The tree, its 238 leaves, entry 91, header 59 and reset 16 are unchanged. The old separate comparison state is gone. Reversing the edit recovers both SEFA180 input hashes for the table and layout.

| State and input | SEFA180 | SEFA179 |
|---|---|---|
| 40, 0 | 0 L 179 | 0 L 120 |
| 44, 0 | 0 L 180 | 0 L 179 |
| 120, 1 | 1 L 62 | 1 R 155 |
| 155, 1 | 1 L 61 | 1 R 98 |
| 179, 0 | 0 L 120 | halt label |
| 179, 1 | 1 L 69 | halt label |

All other rows agree. In the 4398 merged phases state 155 has 226 ordinary visits from state 158 reading zero. Of these, 182 read zero again. On the other 44, the one at the head has a zero on the right, so the sequence of states 155, 98, 71 preserves both bits and reaches 61 one cell left, matching the old result. There are also 49 visits from state 120 reading one. In 48 cases state 155 reads zero and the route ends three cells left, at 62 in 25 cases and at 69 in 23. In the remaining case state 155 reads one with a one to its right. States 155, 98, 161, 86 preserve the bits and reach 62 two cells left. These are counts in the finite verification. The initial blank run never visits 155 before the checkpoint.

## Controller and transfer

The unique halt is from 44 on zero. All thirteen tape rewrites and the selector scans pass. At move 433500 the state is 127, head −10, with 581 marks, address 342, padding 444 and registers \(0,0,9,0,31,0,49\) in order \(O,T,R,B,C,L,S\). The merged analysis gives 2998 sites, 2707 distinct issued windows, 4398 phases and 4460 selector visits. The maximum is 333 moves per phase with at most two extra zero tests. The respective extra test counts for \(L,C,O\) are 58, 2, 3. Tracking individual register masks gives 202816 site/window/mask triples and 4106 cached phase inputs. Both analyses include installation of the missing eighth slot.

The partial header `C*+` leaves 993 over tail 49, with no extra saved zero. The ten blocks take \(c=41-a\) at \(a=9,\ldots,0\). The first 128 outputs have minimum 28 and maximum bit length 1385 at output 118. The forced comparison discards output 130, of 46 bits, and loads output 129, of 75 bits, as cache. For the list pairing \(D(x,y)=(x+y)(x+y+1)/2+y\), the installation debit \(D(x,y)-1=D(x+1,y-1)\) for \(y>0\) shifts the 128 retained values and the header up by one and leaves tail \(48=D(6,D(2,0))\). The virtual first comparison observes zero. The 130 succeeding observations see the shifted entries and six. Reset consumes two before it can be observed, leaving cursor two and bottom three.

For an epoch starting at \(x\) there are at most \(2x\) blocks and \(27x+1\) commands, hence at most \(669x+7\) stages. Use the SEFA181 horizon, proof-word and register bounds with the new startup values. With \(J=2^{16}(N+1)^2\) and \(Z=2^{2^{10+80J}}\), the file lemma in *Elementary bounds for three Fusion proof searches* gives the time estimate
\[
 433500+(Z^2+1)(333+192Z^2)\le Z^6\le Z^{12}.
\]
Thus elementary arithmetic \(E\) proves halting equivalent to the same numerical alarm. The theory arguments in §§3–7 of Scaled.tex concern only these rows. For \(U=E+\mathsf{Tower}\), \(E\) proves \(\mathrm{Con}(U)\) implies divergence, and \(U\) proves divergence equivalent to \(\mathrm{Con}(U)\). The implication from divergence to \(\mathrm{Con}(U)\) uses tower-bounded cut elimination inside \(U\).

For \(n\ge179\), pad and rename the halt target. In \(E+\mathrm{Con}(U)\) print a \(U\)-proof of survival through any given \(m\) moves. A \(U\)-proof that every such halter stops by \(m\) would give a \(U\)-proof of divergence and then, by the fixed internal implication, of \(\mathrm{Con}(U)\). The formalized second incompleteness proof then yields a \(U\)-proof that \(U\) cannot prove its own consistency. Checking the constructed consistency proof on numerals in \(U\) proves the opposite statement. Together they give a refutation. The outer proof operations are elementary. Ordinary consistency suffices for this numerical nonprovability. Excluding a \(U\)-proof of the false halting assertion separately uses arithmetic 1-consistency.
