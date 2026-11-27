# Current EFA results

27 November 2026, after the three-agent review pass.

The strongest accepted ordinary-consistency implementation in this archive is [EFA1887](../releases/efa1887-efa-v6.0.md). At independently reviewed paper-proof level, EFA1 proves ordinary Con(EFA1) if and only if the exact 1,887-state binary blank-tape machine has no full written halting history. The new table saves 35 states over EFA1922. All five isolated reproduction checks and the coordinator's separate Python projection check passed. No Lean certification or state minimality is claimed.

The unchanged 303-state candidate retains its earlier external ordinary-EFA1 calibration. The open issue is the internal ordinary-proof comparison in EFA1. Its status is:

| Connection | Current evidence |
|---|---|
| Raw-calculus refutation to full literal halting history, internally in EFA1 | Independently reviewed elementary paper bounds, including every earlier candidate, persistent store, spare cells and tape gap. |
| Full literal halting history to raw-calculus refutation, internally in EFA1 | Independently reviewed bounded extraction with explicit shadow-stack proof annotations. |
| Raw-calculus proof to the exact Equation DAG, and back | Concrete extraction and reinsertion with elementary bounds; finite coding and corruption checks reproduced. |
| Equation DAG to ordinary EFA1 proof | Six ordinary equality-template families have been printed and checked. Arithmetic, pairing, digit traces, bounded sums, graph and quantifier templates remain incomplete. |
| Unrestricted ordinary EFA1 refutation to raw-calculus refutation | Open. Needs an EFA-verifiable elementary proof transformation ending in an actual raw refutation. |
| Ordinary Con(EFA1) iff nonhalting of EFA303, internally in EFA1 | Not yet established. Both ordinary/raw translation directions must be completed. |

The [resource review](efa303-internal-20261127/independent/RESOURCE-REVIEW.md) removes the execution-bound concern at paper level. The [reverse-transport checkpoint](efa303-internal-20261127/independent/REVERSE-ADVANCE.md) supplies raw Horn preprocessing and six ordinary equality families, with a named inventory of missing templates. It avoids inventing a refutation as a test case.

The [forward-transport checkpoint](efa303-ordinary-transport-20261127/ATTEMPTS.md) exhibits short ordinary proofs whose numerical witnesses grow as variable-height exponentiation towers. This rules out a uniform numerical-evaluation shortcut. The witness terms remain short, so the example does not show that a symbolic refutation translator is impossible, or prove a lower bound for the desired translation.

The coordinator read both research notes and reproduced the forward and reverse finite checks in separate copies. The forward run checked 68 depths through 512 and rejected 18 corruptions. The reverse checks covered all nineteen schemas, raw/equation integer coding, six equality families and their negative controls. Every pinned input remained unchanged. These are partial research results and source-level mathematical arguments, not a completed EFA303 ordinary-consistency theorem.

Receipts: [forward reproduction](../evidence/efa303-forward-reproduction.json), [reverse reproduction](../evidence/efa303-reverse-reproduction.json). The original resource and author snapshots remain immutable. All three agents finished this bounded pass; further work is the specified logical translation problem.
