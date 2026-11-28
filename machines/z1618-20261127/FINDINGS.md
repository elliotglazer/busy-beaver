# Findings ledger

| Construction or check | Observed result |
|---|---|
| Predecessor | Z1637 implements the same 46-clause ordinary prover with a 95-instruction bit-stack interpreter and a 5,862-bit ROM. Its longest payload zero run is seven. |
| Prefix reorientation | Swapping both children at code prefix 10 changes the third bit of every codeword beginning with 10. Both trie decoders and every encoded record use the new orientation. The longest zero run becomes five. |
| Finite search | All 64 orientations of the seven-symbol Huffman tree at widths 6 through 10 gave 320 raw cases. Both fold orders were evaluated on 16 lowest raw cases and the original width-eight control. search-receipt.json contains the complete raw ranks and 34 fold outcomes. |
| Selected candidate | Flip mask 4 and width 8 yielded 2,019 raw labels. The reverse fold produced 1,618, the other order 1,623. The same original orientation at width 8 reproduced 1,637. Other measured reverse/forward minima include 1,621, 1,622, 1,651 and 1,656. |
| Startup | The shorter marker lowered the converter from 125 to 104 states and the printer went from 988 to 979. Startup fell from 69,379,705 literal transitions to 69,377,315. |
| Source controls | Independent codeword decoding preserved all 46 records, 2,704 operations and 251 raw unary fields, including every bit offset. A wrong decoder leaf was rejected. Seven named proof fixtures, 276 record tests, 552 malformed cases, 252 splice tests, 24 parse cases and 30 reset cases passed. |
| Physical controls | Header mutations in emission, return and graft were rejected. A first-write discrepancy in the literal table was rejected. Packed-history checks on a one-step synthetic machine accepted its exact rectangle and rejected twelve bit flips, an oversize payload and an invalid zero-duration witness. |

The state comparison concerns this bounded family and its fixed fold orders. It gives no global minimality claim.
