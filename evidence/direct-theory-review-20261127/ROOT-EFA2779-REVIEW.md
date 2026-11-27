# Coordinator review of EFA2779

27 November 2026. Scope: the ordinary EFA1 endpoint, the physical reduction, the complete manuscript, and reproducibility from the frozen publication copy.

## Exact artifacts

The 2,779-state table has SHA256 5a847cdc3a36117855fbcdc6a4c0ae6aa8c88b387cc230d8b52438b1bfdfe0a1. The projection certificate is b8a19de3a3c54727dae1f1542263f64401b7c351d5e286e1ab41b74991346157. The complete PDF is 6774b5c02d0f5e280325f228507ec35953363204bb70945e62b1efd0cd60ef2a; its TeX is 3d952410b11f36be69f257206b1d9cacc2766ca86fefc66b029653d2194663c7.

The baseline, reduction and volume manifests have respective digests b2940d750695269fd99f0892c2b67b27cf30eb16e12ef6bf5391190c0f857bf4, 29babcff8ea2ed2efeaf460cf1a19b746e7aef6d17f116aaf33dd21e482517a1 and 6edb3233abb85cd71b95d10f92e867a892c5a3e24f6a74d359c8ea29f27b4285. All 125 bound original files were copied unchanged. Historical status wording inside those originals is retained; the release target and this record give the subsequent coordinator disposition.

## Mathematical composition

The earlier ordinary EFA9840 review remains applicable: the named-variable Hilbert predicate, de Bruijn syntax with capture-avoiding action certificates, all 61 clauses, ordinary induction with parameters and unrestricted intermediate formulas are unchanged. There is no bounded-proof substitution. The shortlex counter, top-down certificate semantics, ROM and 188-instruction VM are unchanged.

The new common stack engine maintains a delimiter-framed file of 13 stacks, with a blank left guard and a finite scratch address. Push and pop shift finite suffixes and preserve the arbitrary left exterior. The all-size proof is induction on the remaining copied suffix. Finite local windows check the actual binary implementation of these specified operations. The 8-bit address writer overwrites all old scratch bits. Return decoding uses the address and actual stack outcome. The two guard cells are respected.

The retained row set includes the whole literal blank initializer and boot, every old scratch pattern for every instruction, every valid instruction outcome, and every core neighborhood permitted by the file invariant. Home reads only a delimiter. Seek cannot pass the final delimiter even when the last stack is empty. Trap is excluded by the invariant, and done states are handled by the return windows. Hence this is coverage of arbitrary valid runs, not coverage inferred from the sampled full-file fixtures.

Each retained row satisfies the exact write, direction and mapped-successor equation. Every mapped working control is a working control; the raw halt maps to halt. Forward simulation follows by induction on the literal valid run. Reverse simulation uses determinism and the unique raw valid execution, whose mapped working state cannot equal the projected halt. The explicit polynomial expansion bound covers at most t+1 positive-duration VM instructions from an alleged t-step projected history.

The final elementary bounds are given explicitly in Part II, Section 6. They use the unchanged M(L), T(L), physical cost 100(M(L)+40)(T(L)+1), and reverse bound 1946759+100(t+2)(10951+t+20). These suffice for the full rectangular histories and fixed-height elementary proof translations. The argument uses EFA bounded induction, not an inference that all primitive recursive functions are EFA-total.

The complete volume specifies the final 12-bit control field and all physical history fields. Its 25 pages contain the complete two papers. The inherited ordinary proof, the new physical proof, and the final history convention compose to the announced EFA-internal equivalence.

## Computational and document checks

The publication-copy verifier checked all 125 pinned files before and after replay. Six Node commands regenerated eight exact outputs, including both intermediate tables, the final table and projection, and the independent review receipt. Python 3.12.14 and Node 24.22.3 were used. The receipt records complete commands and outputs.

The independent review reconstructs all 5,565 marked rows without calling the author's coverage or folding functions, and verifies 2,779 working images and one covered halt. Its exact receipt was reproduced. The authored negative controls reject three glue corruptions and one projected output-bit corruption. The accepting toy takes 29,545 literal steps. Finite examples supplement the arbitrary-file argument.

The coordinator independently rendered and visually inspected all 25 pages of the final PDF. No clipping, missing pages, or formula overflow was found. The included 20 proof pages have the same normalized extracted text as the source PDFs. Pixel identity is not claimed: embedding changes their rasterization. The render manifest is retained with this review.

## Findings and disposition

The baseline physical-versus-canonical spec-hash mistake was already repaired and its preimage retained. The final papers use the physical-byte digest. Donor Markdown examples are labeled as Z-specific references; the EFA-specific manuscript supplies the applicable counts and internal bounds. The smaller EFA303 internal calibration remains open. Earlier EFA9840 evidence is not rewritten as evidence for this machine.

The assembled paper and exact computation support Protocol_A tracked author verification of this EFA2779 endpoint. Independent agent and coordinator reviews add their stated scopes; neither is Lean or independent human verification. No known required mathematical or source check remains open for this release. No global-record claim is made.
