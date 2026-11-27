# EFA2779 physical projection, independent review

27 November 2026. I reviewed the decoded-header realization and the restriction of the flattening equations to reachable read rows for the fixed EFA program. I also checked the elementary reverse bound in the EFA physical manuscript. This review does not independently re-establish the ordinary grammar rules or the ordinary named-proof conversion. Those are inherited from the separate EFA9840 review; the EFA application uses the same rule data and abstract program.

## Actual objects and replay

The implementation check-efa.mjs reads the actual ordinary EFA specification, creates its bit-stack program, and builds the unfactored physical engine from the checked compiler. It independently parses efa2779.tm and the proposed state map. It represents each sample tape as a set of integer positions, with true heads and writes in a raw physical simulation. Before every step it checks the corresponding projected action against the separately parsed literal. This replay has no dependency on cover, foldPartial or the author's projection-checking routine. It shares the fixed spec, source generator, header compiler and loader as recorded in receipt.json.

The source program has 188 instructions, 13 stacks and eight address bits. The physical engine has 1,452 states before prefixing 1,824 loader states. Its raw total is 3,276; the final table has 2,779 classes. The checker took the 1,946,757 startup transitions from a blank tape, verified every initialized bit and the home/guard/right-exterior conditions at physical coordinate -21,903, and followed the two boot transitions into the right VM instruction.

| Phase | Complete cases | Distinct raw rows |
|---|---:|---:|
| Blank startup and boot | One deterministic trajectory | 3,196 |
| Address emission | 188 × 256 = 48,128 | 1,256 |
| Physical return | 106 pushes + 3 × 82 pops = 352 | 678 |
| Valid local four-symbol steps | 912 | 435 |
| Union | | 5,565 |

The row sets in this instance are disjoint across these phases. Every raw read of the four-symbol emulator remained within the selected four-bit window. It reached the proper next logical control, preserved neighbor bits, wrote the intended two-bit symbol and made the required signed displacement. Every glue replay had the intended endpoint, complete tape mask and head after 18 literal steps. All 2,779 final working labels occurred as an image. Exactly one covered raw action led to the designated halt label.

## Why all finite stack frames are covered

The file begins at home with D, separates its 13 finite data words by delimiters and has a final D. Stack operands are indices 0 through 12. At home only D can be read. Starting just to its right, a seek with operand j skips exactly j delimiters before testing the target top. Empty stacks contribute one delimiter. The symbol after the preceding delimiter is either the selected top or its closing delimiter, and every skipped symbol precedes that delimiter. Thus even the final empty stack stops at the final D, before the first exterior E. These two restrictions account for all symbol exclusions in live wide phases. Trap has no incoming transition on such an execution. The three done anchors are covered by the return family.

A push carries each displaced symbol right through the old final D, moving that delimiter into the first exterior E. A nonempty pop copies succeeding symbols left and clears the obsolete last delimiter; an empty pop leaves the words unchanged. The leftward scan stops at the guard E and the next wide state is the completed-outcome base at home. Both scans are justified by induction on the unprocessed suffix length. Other live phases were checked for every symbol even when the invariant would have allowed fewer. The four possible assignments to the two neighbor bits exhaust everything outside the current logical symbol that a binary simulation could read. The guard separates any arbitrarily old header data from a full leftward file scan. Emission overwrites all eight address bits before the selected operation. The decoders preserve the store and header, and the local checks incorporate every assignment actually allowed. Accordingly the 5,565 row union holds at every bounded internal time, for unbounded file lengths. The 940 representative whole-instruction experiments play no part in this conclusion.

Since f(0)=0 and every covered action preserves write, move and working-or-halt successor under f, an induction along a raw trajectory gives the identical literal tape and head on the pointed-to projected trajectory. A projected rectangle ending in halt cannot outrun the accepting raw run: if a matched raw row were still working, its f-image there would also be working. An input rectangle of duration t needs at most t+1 positive-duration VM paths to force this comparison. The file contains 10,951 logical symbols initially and grows by at most one on each VM instruction. The manuscript's bound 1,946,759 + 100(t+2)(10,951+t+20) dominates the resulting literal replay, including startup. Coding the rectangle takes a single exponential of a fixed polynomial. Together with the previously checked ordinary proof-to-script bounds, bounded induction in EFA suffices for both physical witness directions.

## Findings and scope

No fault in the finite projection or its unbounded frame argument was found. The generic donor proof files initially spoke of Z's 2,803 and 2,364 states, and did not state the new EFA physical time bound. The EFA author now supplies an EFA-specific physical manuscript with the actual 3,276 and 2,779 labels, the explicit elementary reverse bound, and the correct coverage counts. The copied donor texts should be identified as Z examples in any release. The physical addendum refers to the frozen ordinary-theory proof; a complete release should bind or assemble that proof with the reduced-machine addendum.

Reviewed EFA physical TeX SHA-256 5b4a6d0ff67a66d03798b90ba05088badbcf6b10691cf4f539f2505e50dd9da2. Independent replay source SHA-256 09620988d6ea8426f53c4ff3f075c385adaa4ddb5bf423437732d71138db2b04. Output receipt SHA-256 64a1041f07ae67787959dc0e98d74b13daeffa987b33494680c162a368393f2a. The machine SHA-256 is 5a847cdc3a36117855fbcdc6a4c0ae6aa8c88b387cc230d8b52438b1bfdfe0a1, and the certificate SHA-256 is b8a19de3a3c54727dae1f1542263f64401b7c351d5e286e1ab41b74991346157. Run node check-efa.mjs from this directory with the EFA project in the adjacent efa-champion-20261127 directory. Node v24.22.3.

