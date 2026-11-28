# KP1413: fused compiler transfer from KP1677

The winner is fused-hill.tm, a blank two-way binary machine with 1,413 working states, 2,826 rows, start 0, and distinguished halt 1413. SHA-256 is 5ed37a6640f047795e56457c8f30333ece48af665fb8f1f3601addde3b5d940f. It saves 264 working states relative to KP1677. Both implement the same 48 ground clauses for ordinary classical KP with successor-closed Infinity and full parameterized set induction. This is a paper-level compiler transfer with finite executable bindings.

## Exact proof-language comparison

rules.json is a byte copy of ../compact-set-schemata-20261127/kp-schema-20261127/open-rules.json, pinned by SHA-256 f68076af555832b78d6336bd014d97fd134bb7c588b462e6798d911d4d03824e. The new VM retains the predecessor's typed binary constructor tags, separate bounded-matrix judgment, parameter/freshness and substitution premises, exact strong bounded Collection, weak Union, full set-induction rule and goal Th(F). The ordinary KP proof transformations are in ../compact-set-schemata-20261127/kp-schema-20261127/FINDINGS.md. This port changes neither the ordinary theory nor its proof rules.

verify.mjs expands the records from *both* old and new ROM streams. It accounts for their different prefix dictionaries, unary copy distances on the new machine, and the order of all fields, goals and premises. It independently constructs the list of primitive operations from the actual rule trees. All 2,292 operations across 48 records equal both decoded streams. The new ROM is 5,242 bits and the reordered stack program has 98 instructions. The new binary file need not agree step-for-step with KP1677.

## Search and physical verification

The new machine uses the Z₂1356 pooled stack decoder with deferred cursor clearing, unary copy distances, retained argument pool, dense loader and fused VM return/next-address emission. The initial fixed dictionary choice gave a 1,433-state folded table. We tried 36 phrase-count/Huffman orientation pairs at a fixed eight-bit loader block size. The best identity-order orientation used one phrase and flip mask 5. A scan of 64 fold orders reached 1,419; a 1,536-trial deterministic local search on the selected fold order reached 1,413 at trial 568. These are upper results for this search. No minimality is established.

Every P operation parses a complete self-delimited tree from the input before proceeding. The current record's fields form a prefix of the retained argument stack, in reverse declaration order. Each emitted unary distance is strictly within that prefix; the byte-level comparison verifies each such distance. Arbitrary older fields therefore have no influence on any splice. A splice restores the entire pool. On a rejection the pool is cleared before the next candidate, and the old cursor is cleared by the next nonempty dispatch before it is used. Each field is charged to bits already consumed in the current trial. Retention therefore costs at most the trial's parsed input length beyond fixed scratch terms. The unchanged preorder proof-word argument accepts exactly finite closed proof trees, including the original handling of unused suffixes when all pending goals have been discharged. Conversely recording each successful command and its ordered pending goals recovers a genuine proof tree. Shortlex candidate enumeration and bounded simulation transfer the predecessor's primitive-recursive finite-witness argument, using this VM's own ROM and startup constants.

For the actual reordered program the covering checker ran 303 address emission cases, 194 branch returns and 816 bounded wide-operation windows. It starts the successor emitter from the *observed predecessor instruction address* left on scratch after a fused return; a full untouched emitter entry is needed only at boot, and reentry of the start instruction through a VM edge is included separately. The wide windows enumerate both surrounding bits, all required input symbols outside trap/done, the delimiter at home, and the nonblank symbols at seek. The inherited file-shape invariant is required for this reachability restriction: operations begin at home and bounded seek ends on a delimiter of the actual stack file. The fused header and wide-body correctness arguments are those of the donor; coverage for the new rule/program instance is freshly generated.

The independent verifier replayed all 48 source commands with two asymmetric assignments and a nonempty retained old pool, verifying pending premises, input tail, ROM, and restored current/previous pool. All 96 altered heads were rejected. It parsed every output table row, checked all 2,908 covered transition equations from the 1,983-control raw table, and found exactly one covered edge to halt. A corrupted initial write and a zero coverage mask both failed. Two independent finite tapes then replayed the raw and dense tables for each of the 55,494,168 literal blank startup steps. The final head is -5,270, with the complete expected stack image, two blank guard bits, and 659 ones in the left exterior. This proves the measured finite statements. The universal transfer to complete halting histories uses the invariant above, rather than unrestricted equivalence on arbitrary raw tapes or an end-to-end kernel proof.

## Reproduction

With the sibling workspace packets in place, run the following from this folder:

    node search.mjs
    node fused-fold.mjs
    node hill.mjs
    node verify.mjs

For the frozen winner only the final command is needed. The verifier imports no compiler modules. It reads the original KP1677 rule bytes, tag receipt and winner-init.json to check the two independently decoded rule images. settings.json pins the winning compile. search.json, fused-results.json and fused-hill-results.json contain the search results. program.json, fused-raw.json, fused-mask.bin, fused-coverage.json, fused-hill.json, fused-hill.tm and verified.json are the bound machine artifacts. The two source-code donor roots are ../kp-z2-hulls-20261128/z2-membership/multicode/{z1618-20261127,efa-fused-20261127}. The input digest list is in dependencies.sha256.

## Printer experiment

In the raw table, 893 states print the payload and 137 convert its representation before dispatch. The supplied variable-length segmentation search tested sharing suffixes across equal-length words. Its best cost estimate was 907 printer states. The released table uses the existing 893-state printer. Run `python printer/search.py` to repeat this comparison.
