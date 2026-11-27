# Coordinator review: Z2364

27 November 2026. Conventional paper/source review of the exact ordinary-Z endpoint over PRA. No Lean or independent human certification is claimed.

The literal table has 2,364 working states, 4,728 rows, initial state 0 and separate halt 2364. Its SHA256 is 0c8fcb607b6bd079ebcc7c3633c26190a2bbbe90f5a19f13f550a72c5ed87e38. The 46-clause ordinary-Z proof calculus, 189-instruction bit-stack program and 7,088-bit rule image are unchanged from the reviewed Z9677 packet. Foundation and full Separation are included; Choice and Replacement are absent. Earlier arbitrary first-order formulas and the literal full-history criterion remain unchanged.

## Physical reduction

I read header.mjs, partial.mjs, check-partial.mjs, the header and partial-coverage proofs, and the manuscript assembler. The combined manuscript retains the full original proof and all 46 clauses. The new flat control width is 12 bits.

The common stack core is sound on arbitrary finite delimiter-separated files. Its seek phase stops before the exterior blank because the selected index is a valid stack index, including when the last stack is empty. Push carries the displaced suffix; pop copies that suffix left and clears the obsolete last delimiter. Return meets the left guard before the address scratch. The emitter overwrites every scratch bit, so startup garbage farther left and arbitrary previous addresses do not invalidate the invariant.

For the final partial quotient, the retained raw rows cover the exact loader and boot, every entry for every scratch assignment, all three pop outcomes and the one possible push outcome, and every valid wide-control/symbol case with both neighboring bits arbitrary. Trap is excluded by the file invariant. Done is an aligned boundary handled by the return code. No transition inside a wide expansion enters a done base control prematurely. Home admits only D; seek admits D and data, including the final empty stack delimiter.

The independent literal checker verifies the proposed map on every covered action. Injectivity is unnecessary: equal written bit, head move and mapped successor suffice. Working states map to working states and raw halt maps to the separate halt. Although unmarked rows have arbitrary nonhalting defaults, deterministic induction from blank never reaches one. Reverse extraction expands the unique raw trajectory for at most T+1 positive-length instructions and compares it with a supplied T-step flat history. An alleged extra halt contradicts that comparison. These bounded scans, finite trajectories and witness transformations are primitive recursive and verified by the stated PRA inductions.

The implementation's finite host bounds are now explicit. The abstract uniform construction is not confused with unbounded JavaScript integers. The actual fixed input fits all checked action and array bounds.

## Reproduction and visual checks

A clean copy of all 40 bound source files ran both header builders, the partial builder, the independent literal comparison and manuscript assembly. All 8 generated tables/receipts/certificate/TeX outputs reproduced exactly. The independent mask reconstruction uses a separate tape-set runner and explicit read windows, with no import of cover or foldPartial. It checks 4,760 raw equations, all 2,364 working images and one covered halt; a subsequent comparison agrees at all 5,606 raw row positions. This independent reconstruction shares the fixed header compiler and loader, which is stated in its review.

Root rendered and inspected all 12 final PDF pages, including the complete calculus appendix. No clipping, overlapping text or missing mathematical glyphs was observed. PDF SHA256 is 60f1540ed166b44113b9751d99a14a62ba6d18ea19a1b0c2b16616302f418201. A final publication-copy receipt supplies the input/output bindings and repeats the independent reconstruction with path-only adapters.

## Conclusion

Accepted at paper-proof scope: PRA proves ordinary Con(Z) iff literal blank-tape nonhalting of this exact machine. Finite checks support the unbounded invariant argument; representative tests alone do not prove it. This is a reduction of our direct baseline, not a global championship or minimality claim. No Q or EFA theorem is inferred from this review.
