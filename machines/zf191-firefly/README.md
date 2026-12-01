# ZF191 audit

**FireflySentinel’s 191-state ZF machine.** The upstream author credits Gemini 4 Neon for the new construction. It improves James Chang’s ZF192 by permuting the register file and resynthesizing the control table. [Original repository at the audited revision](https://github.com/FireflySentinel/busy-beaver-llm-experiment/tree/375beaa2ebff6ff9b7fcb45723c13831a4f6e38e) · [Predecessor at the comparison revision](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192)

[Paper (PDF)](paper.pdf) · [Paper (editable)](paper.md) · [Literal table](zf191.tm) · [Audit brief](PROJECT.md). The paper proves the numerical BB(191) bound for ZF, ZFC and predicative NBG with global choice over EFA plus the corresponding ordinary consistency assertion. The underlying machine and ZF statements are formalized in the upstream Lean project.

## Evidence

| ID | Checked input | Result and use |
|---|---|---|
| T1 | Table SHA-256 `e236558c14e3c4b16dbc260c042bf85942d2c59ceada4d44bd1646dea820e40d` | 191 working states, 382 transitions, 2 halt arms. Every working state is reachable in the directed transition graph. Independent sparse-tape replay checks both full startup configurations in paper §1. |
| T2 | Source JSON SHA-256 `be10c4e92d85f977e774830122589b816b2cb7f40adaa5d0becfde7d38bd6d70` | 3,689 source sites, 3,379 retained; maximum consecutive unconditional jumps is 3 across the original CFG. Upstream source preflight compares the data to the Lean declarations. |
| T3 | Predecessor and audited Git trees | Both have Support tree `d69009e706bc559de64dad488d7b241f13e60f1f` and Vendor tree `c2730600e8f9408fa70b0886a83fda201cdb47c4`. Register search, raw calculus and inherited metatheory are unchanged. Paper §§2–3 use these identities. |
| T4 | Standalone challenge vs. predecessor | Arithmetic, set theory including unrestricted parameter schemas, soundness and BinaryTape namespace blocks agree textually up to line endings. Removing the table literal, normalizing whitespace and renaming 191 to 192 makes the full challenge texts identical. The normalized SHA-256 is checked by the replay. Both raw files have been compared directly. |
| T5 | Actual source-frame implementation | Starting padding 28, fixed tail of 13 cells, logical seed at PC 22 with register 0 equal to 2. The permutation and its inverse are checked in `Machine/Control/Checks.lean`. Increment and positive decrement return with one more padding cell, while jump and zero decrement preserve the padding. These cases pay for the physical lookahead in §3. |
| L1 | Lean solution and independent statement | The statement module imports Std and has two challenge placeholders. The solution's import closure excludes it. See the verification receipt below for the fresh build and axiom checks. |
| P1 | EFA positive extraction and fixed proof inside each object theory | Paper §§3–4 check the changed simulation constants and reuse the [ordinary proof printer](../../research-notes/sefa-bb-determination-20261127/zfc/SEFA-ZFC192.md), [choiceless ZF case](../../research-notes/sefa-bb-determination-20261127/zfc/ZF192-COROLLARY.md) and [predicative NBG case](../../research-notes/efa-row-bounds-20261129/NBG192-audit.md). This establishes the numerical result under consistency alone. |
| X1 | Deliberately damaged archive copy | Reversing the direction in the transition for state 0, read 0 caused the local replay to reject the table. |

## Reproduction

[Local nanoda replay: 25,462 declarations checked with no errors](external-checks.md) · [Upstream verifier report excerpt](upstream-preflight-excerpt.json) · [Typesetting source](paper.tex)

The [fresh Lean build and axiom receipt](lean-receipt.txt) covers 1,722 build jobs and ten checked declarations. Both exported theorem proofs use only `propext`, `Classical.choice` and `Quot.sound`. The independent comparison of the five definitions occurring in the two theorem types matched all 24,434 export records after resolving names and ignoring names of bound variables. `compare-exports.py` retains de Bruijn variable indices, expression types and definition bodies.

FireflySentinel’s [Palomar preflight run](https://github.com/FireflySentinel/busy-beaver-llm-experiment/actions/runs/46560426318) also passed at the audited commit. Its [mechanical report](https://github.com/FireflySentinel/busy-beaver-llm-experiment/actions/runs/46560426318/artifacts/15446928990) records acceptance by nanoda and the default Lean kernel, plus a successful con-ron check. It reports zero errors and one review-size warning for the standalone Challenge file. SHA-256 of the uncompressed report is `9e68274a9303c6083dca8a59ed2a7736ee01a4aa9e885b67cf6f5c31992d2375`. The [wiki revision](https://wiki.bbchallenge.org/w/index.php?title=Logical_independence&oldid=11967) cites the original table and proof.

Clone the upstream repository and check out `375beaa2ebff6ff9b7fcb45723c13831a4f6e38e`. Use a Linux checkout or LF-preserving Git archive for the byte-level source hashes. The independent replay reads the original Git objects and compares them to the licensed table in this directory.

```sh
node replay.mjs /path/to/busy-beaver-llm-experiment
cd /path/to/busy-beaver-llm-experiment/ZF191
python3 check.py
lake exe cache get
LEAN_NUM_THREADS=3 lake build +ZF191.Solution +ZF191.Challenge
lake env lean Audit.lean > axioms.log
python3 check.py --audit axioms.log
# From this same built upstream directory:
bash /path/to/this-audit/kernel-replay.sh
```

The replay used Node 24.22.3. It reproduced both startup triples, all graph counts and the longest jump chain. The local Lean 4.35.0 build began with an empty project build directory and reused dependency artifacts at the source revisions recorded in the manifest. Table and source data are attributed under the [upstream MIT licence](LICENSE.upstream). The audit does not redistribute the vendored Foundation library.
