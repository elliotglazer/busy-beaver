# Q105611 over B with segmented halting

This packet proves, at independently reviewed conventional paper level,

    IΔ0+Ω1 ⊢ Con_Gγ(Q) ↔ ¬∃D SH_M(D).

M is the included deterministic binary blank-tape machine with 105,611 working states. Gγ is ordinary unrestricted first-order Q consistency. SH is the included generic segmented-circuit predicate, checking every indexed literal transition, exact blank start, joins and first halt.

The main paper is q105611-b-sh.pdf; its complete TeX and local source generator are included. The accepted mathematical source and all machine artifacts are pinned in MANIFEST.json and the independent review snapshot.

The paper does not prove the corresponding full-rectangular-history equivalence inside B. EFA proves the SH/full-history comparison. In the standard natural numbers both predicates describe the same conventional deterministic machine. This distinction is part of the theorem, not an omitted verification task. No Lean proof or serialized formal B proof is claimed.

## Reproduction

Install Python 3.10+ and Node.js 20+; no third-party packages or network services are required.

    python reproduce.py --verify-only
    python reproduce.py
    python reproduce.py --full

Use --node PATH if Node is not on PATH. Verification checks every manifest entry. The default run makes a fresh temporary copy from that manifest and performs seven read-only source, proof-checker, compiler, initialization and circuit tests. It checks that the copied inputs retain their hashes.

The --full run also performs every-rule positive-prefix stack-machine tests and the independent complete literal replay through canonical candidate 4. The latter executes over 6.3 billion literal steps and can take substantial time. Tests that accept theorem prefixes change only the final False guard in memory; production files retain literal False.

For the PDF, run python build_paper.py, followed by two runs of:

    pdflatex -interaction=nonstopmode -halt-on-error q105611-b-sh.tex

The mathematical source, compiler and table are local. No imports from another research checkout are required. A historical baseline diagnostic retained in the source folder has a deliberately insufficient two-billion-step test budget; the completed physical reproduction entry is the independent replay selected by reproduce.py --full.

## Principal identities

- Literal table SHA256: 7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590.
- Ordinary checker SHA256: 618ba424f7ab959cbf88ebe0f0c429d87d1103521df4f2205d73f0145c80f361.
- Binary-stack compiler SHA256: 4046b6b23bc87d8333b6c26ee855c68d146d952c4250eaae817fb42135c5157f.
- RAM program SHA256: 28b437ca2a9a332139f7924564ebcda86b57786ba1725da0686979dd4da8dea8.
- Stack program SHA256: 617dc657237ebaaa2368e2c8b06765ee397d62736acb000c18f5d765e7440940.

There is no state-count optimization claim. The construction was frozen once it supplied the requested exact internal consistency statement under SH.
