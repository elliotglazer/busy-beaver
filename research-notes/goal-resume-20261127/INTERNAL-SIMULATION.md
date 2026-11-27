# Internal reflection of halting from positive macrostep contracts

27 November 2026. Working paper for the ZF191 goal.

## Status and scope

This note proves a general simulation lemma inside ZF. It explains how to supply the reverse simulation direction omitted from the published ZF192 nonstandard-history theorem, provided the specified local contracts are internalized. It is not a 191-state construction, not a completed audit of the ZF192 source-to-ordinary-ZF calibration, and not a new Lean theorem.

The literal baseline is jamesyc/BusyBeaver at commit 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc, ZF192/data/zf192.tm. The source and correspondence are ZF192/data/source.json and the paper's Sections 3–7. Every hypothesis below concerns syntactic finite histories and codes. None asserts Con(ZF) or soundness of ZF.

## Definitions

Let P be a deterministic partial physical transition function on coded finite-support tapes. The distinguished halt control has no outgoing transition. A P-history of length t contains t transitions and t+1 configurations.

Let R be a deterministic source program with an initial configuration r0. Normalize each finite string of unconditional jumps into the next arithmetic or halt instruction. For ZF192 the published correspondence bounds each such string by three jumps. The resulting source transition advances one nonhalting normalized instruction.

Let E encode a source configuration as a physical frame, with any extra frame parameters included as explicit source-state components. A projection pi forgets those extra parameters. Do not identify two configurations merely because their registers agree: the exact head, program address, gap, marker, exterior tape and parameters belong to E.

## Required internal contracts

ZF must prove all of the following statements about natural-number codes.

1. A fixed finite blank-start P-history ends at E(r0). No state before that endpoint is halting.

2. For each admissible nonhalting source configuration r, there are an admissible successor r' and a P-history from E(r) to E(r'), with positive length. The decoded program transition relates pi(r) to pi(r'). The history preserves the full exterior tape and the admissibility invariant.

3. For each admissible halting source configuration r, a finite P-history from E(r) reaches the physical halt control.

4. Every history used above consists of actual transitions of the pinned table. In particular a history ending at a nonhalting frame cannot previously visit halt.

Existence and uniqueness of finite history codes must also be available. ZF proves the required recursion and finite-list coding facts. No elementary running-time bound is necessary here.

## The theorem

Under these internal contracts, ZF proves

    P halts from blank  <->  R reaches a halting source configuration.

The source-to-physical implication concatenates the initialization, the finitely many nonhalting macrosteps, and the terminal fragment. Finite recursion, replacement and ordinary induction in ZF justify the concatenation.

For the reverse implication, reason entirely in ZF. Suppose a physical halting history has length T and suppose, for contradiction, that no reachable source configuration is halting.

Recursively apply contract 2 exactly T+1 times starting at r0. This recursion is legitimate under the supposition: at each stage the reached source configuration is admissible and nonhalting. For each stage take the least natural-number code witnessing its macrostep. Least-number selection avoids any appeal to an axiom of choice. Finite recursion collects the configurations and fragments.

Each fragment has at least one transition. Concatenating the fragments and the fixed initialization produces a valid P-history of length L >= T+1 from the same blank configuration. By contract 4 this history contains no halt.

Determinism implies that the two histories agree at every index up to T. This is proved by induction on the index, using the equality of their initial configurations and the uniqueness of the next P-transition. Their index-T configurations therefore agree. The short history is at halt there. Since L>T, the long history has a transition out of this configuration, contrary to the definition of the halt control.

This contradiction proves the reverse implication. Every parameter, including T, is quantified inside ZF. Consequently the proof does not silently restrict T to standard integers when evaluated in a nonstandard model of ZF.

## Application boundaries for ZF192 and proposed reductions

The baseline's finite window has 47 cells. An independent replay checked its 3,379 source entries and 4,339 arithmetic returns against the explicit source graph, including full window equality. These are finite decoder facts, not the whole simulation.

The seven-state register engine still needs its general increment, decrement, zero-test and padding contracts. The paper supplies these by induction over register lengths and block counts. Their mathematical arguments must be carried out with internal natural-number lengths. The frame correspondence must also be included in the admissibility invariant; an arbitrary register vector alone is insufficient.

A changed table satisfying precisely the same full local contracts inherits this lemma. A change justified only at complete transfer loops needs a new normalized source step at those loop boundaries and a proof of positive duration and totality there. One must not reuse an individual-instruction contract that the change invalidates.

To conclude ZF proves Nonhalt(P) iff ordinary Con(ZF), additional internal lemmas are required:

    SourceHalt <-> CRefutation
    exists CRefutation <-> exists ordinary ZFRefutation.

The first is the proof-word compiler and exhaustive-source-search argument. The second is the logical calibration, including the uniform coding of the quotient/model interpretation where that route is used. The present simulation lemma does not replace either lemma or infer them from external equiconsistency.

## References

- ZF192 paper: https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/paper/zf192.tex
- Published scope: https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/docs/provenance.md
- Decoder contracts: https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Machine/Decoder/Sites.lean
