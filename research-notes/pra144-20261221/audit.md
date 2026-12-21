# PRA144 controller audit

The 144-state table passes the independent finite checks. The [published PRA145 machine and word](https://github.com/elliotglazer/busy-beaver/tree/c8dccccc186b24ca6ac2bc5ded30d0e149076335/research-notes/pra145-20261221) provide the reference. The word, its order, the binary leaf tree and all nine guards are unchanged.

## Reproduce

Run `python -B -I -S check_pra144.py path/to/PRA144` with Python 3.10 or later. Optionally append the published PRA145 folder. The standalone mode inverts the edits to recover the old layout and machine, checking both against their [published digests](https://github.com/elliotglazer/busy-beaver/blob/c8dccccc186b24ca6ac2bc5ded30d0e149076335/research-notes/pra145-20261221/SHA256SUMS). The second mode also compares all four original inputs. Both modes passed. The script converts CRLF to LF in memory and uses only the standard library.

| PRA144 input | SHA-256 |
|---|---|
| machine.tm | `32bf762fc88e2088ad805bd6cadede9bca9be5af09c725e164116938d77d495e` |
| word.txt | `b55edcff1b14adc57919d620c528a9d115c63ca53a208f905725ccc9951fb03f` |
| selected.layout | `af085424af0e014c03dae44639e4b970bccd5f2f630e28f25988e18a967f582d` |
| replay.json | `99448a14479f741c03ecd704892643dda24392309d9f26ea053186a79d8f5166` |

## Decoder change

In the old layout merge \(12=(11,1)\) and \(44=(11,3)\) into \(12=(11,-10)\). Change slot \(21=2\cdot10+1\) from \(15\) to \(-34\). Send references to 44 to 12 and decrease labels greater than 44 by one, preserving signs. A negative edge moves back one address bit. Entry becomes 55, header stays 7 and reset stays 33. The new selector list indexes the same words directly. The 93 retained labels, 50 decoder labels and one comparator reconstruct all 288 transitions. The sole halt is \(44,0\mapsto0,L,144\).

In physical numbering send old state 131 to 78 and decrease all higher labels by one, including the halt. Every old transition agrees under this projection except the following three rows. The suffix is in consumption order, ending at the inspected one. Each sequence lists the physical states executing moves on the new table, followed by the exit in its own column.

| Old row | Suffix | New path | Exit | Extra moves | Boot visits | Phase visits |
|---|---|---|---:|---:|---:|---:|
| 78 on 1 | 01 | 78, 74, 73 | 69 | 2 | 0 | 44 |
| 131 on 1 | 111 | 78, 74, 102, 101, 86 | 60 | 4 | 495 | 30 |
| 74 on 1 | 01 | 74, 102, 98, 72, 71, 132, 89 | 81 | 6 | 0 | 81 |

The common zero edge needs no change. On one, state 78 backs up to 74. A preceding zero selects 69. A preceding one backs up to 102, which sees another one on this route and selects the path to 60. In its original uses on one, state 74 instead backs up to a zero at 102, routing to 81. The checker verifies every suffix, read position, unchanged write, exit and net move one cell left on the actual reference launch and phase cases. This argument applies to those contexts. No equivalence on arbitrary address strings is assumed.

## Replay and transfer

The 495 longer boot paths account for \(430128+495\cdot4=432108\) moves from blank input. The full cut agrees with PRA145 at state 127, head offset \(-10\), 579 marks, address 598, padding 443 and registers \((O,T,R,B,C,L,S)=(0,0,9,0,30,0,49)\), with \(W\) absent. All thirteen file identities and selector scans pass.

The checker matches all 3006 phases individually, including their incoming windows, possible positive slots, issued requests, intermediate windows at the extra tests, and final windows. Exactly 2851 lengths are unchanged. The other 155 increase as in the table, adding \(44\cdot2+30\cdot4+81\cdot6=694\) window moves to the verification total, from 388345 to 389039. The unique longest case still takes 351 moves at zero-based site 2007 from state 25 with address 246. It tests L and C on zero before requesting a B decrement. It takes no new detour.

Both traversals reach 2044 sites with 1847 distinct issued windows. The merged check covers 2044 success and 961 failure returns, 3034 requests, one terminal route and at most two extra tests per phase. The additional tests of L, C and O occur 24, 2 and 3 times. A separate positivity-mask analysis visits 140160 triples over 2808 phase inputs. Without consulting hashes, it rejects both old direct destinations on one at 78, the old direct destination on one at 74, and changes at 102, 132 and 127. The boot test rejects 432107 and 430128.

The partial header still gives 931. The 140 letters give minimum 342 among the first 88 values, peak 688 bits at output 82, cache \(F_{89}=8792894377683\) and discard \(F_{90}=29006453860414\). Installation, the ninety nips, hidden bottom three and cursor two are as in PRA145. The same numerical proof system, quotient, positive iterator base, discriminator interpretation, proof compiler and logical transfers apply directly. In the PRA145 notation replace the binary time estimate by
\[
432108+(Z_*^2+1)(351+192Z_*^2)\le T_* .
\]
The unchanged elementary bounds thus give the same halting-to-alarm equivalence. With the prior paper's proof-theoretic arguments, EFA proves divergence equivalent to ordinary PRA consistency. Padding by \(n-144\) states gives the numerical exclusion for \(n\ge144\) in EFA plus consistency of the relevant theory, separately for PRA, \(I\Sigma_1\), \(\mathsf{RCA}_0\) and \(\mathsf{WKL}_0\). The executable verifies finite computations. The unbounded conclusions depend on those mathematical arguments.
