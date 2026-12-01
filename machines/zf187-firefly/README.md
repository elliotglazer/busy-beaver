# ZF187

FireflySentinel published this binary, blank-tape machine with 187 working states. Under ordinary consistency of ZF it runs forever, and ZF cannot prove that it runs forever. Arithmetic Σ₁-soundness of ZF also excludes a ZF proof that it halts. These statements concern the literal transition table. [Original release](https://github.com/FireflySentinel/busy-beaver-llm-experiment/tree/13e4190f8a56988f248bc95ecd2fc4a3958e7996/ZF187) · [Lean solution](https://github.com/FireflySentinel/busy-beaver-llm-experiment/tree/13e4190f8a56988f248bc95ecd2fc4a3958e7996/ZF187/ProofSources/ZF187/Solution.lean)

For each of ZF, ZFC and predicative NBG with global choice, EFA plus the ordinary consistency of the respective theory proves that no proof in that theory assigns a numeral to BB(187). The paper gives the ordinary ZF proof template for the changed axiom, including coincident variable labels, recovers the pointed hull used in the interpretation, and bounds the conversion from a finite physical halt to an ordinary refutation. [Paper (PDF)](paper.pdf) · [TeX source](paper.tex)

## Verification

The independent replay checked 374 transition arms, one halting arm, all 187 working states reachable in the transition graph, both complete tape checkpoints in the paper, and a longest unconditional-jump chain of three across 3,393 sites. State 0 is also a decoder state. Reachability here allows either input bit at each edge. The proof relating the decoder to the enumerator covers all register values.

The upstream source checker passed on the pinned tree. We inspected the mechanical preflight for the same commit and project. Its comparator reports acceptance by Lean and nanoda of the submitted solution against the public challenge. The separate con-ron run reports 23,925 accepted declarations with `--verified`. These kernel results come from the upstream run. The additional numerical theorem for the three theories is a paper proof. [Preflight run](https://github.com/FireflySentinel/busy-beaver-llm-experiment/actions/runs/46613207162) · [Report excerpt](upstream-preflight-excerpt.json)

To reproduce the independent check, clone the original repository, ensure commit `13e4190f8a56988f248bc95ecd2fc4a3958e7996` is present, and run `node replay.mjs /path/to/upstream-clone` in this directory. The script compares the archived bytes, the challenge specification, the support tree and the literal startup configurations. For the upstream source check, run `python3 check.py` in its ZF187 directory at that commit.

The table's SHA-256 is `14e8b5ab169303a068d9706fc48ce70372385c2d2953b279f5f7750d43558262`. The full CI report is the file `mechanical-report.json` in artifact `mechanical-report-preflightzf3` (SHA-256 `610399ef5a194e16ce0121b1f245720a4200d512d35a9e5be6e76bb63ad8456e`). The table is included under the [upstream license](LICENSE.upstream).
