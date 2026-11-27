# Independent review of structured long-output search

Date: 2026-11-27. Additive algorithm-level review.

Source: q218-baseline-20261127/STRUCTURED-LONG-OUTPUT-SEARCH.md, SHA256 7e8ab24552fb77f989319b255f127d5a51cb4df68671e068be6f51ee221b17e8.

## What passes

The proposed phase K=2^k enumerates fewer than 2K program descriptions of length at most k, runs each on a real unary K input for K steps, and tests its output as an ordinary B proof of the search machine's own literal nonhalting sentence. Each phase has polynomial cost in K. Output length can be order K, so its numerical proof code can be exponential in K.

For a fixed binary implementation with the stated extraction invariant, an accepting full history supplies the output proof of nonhalting. That same full history funds a proof of the bounded execution assertion in B, followed by existential introduction. Combining the two gives a B refutation and hence, through the reviewed ordinary comparison, a Q refutation. This is a valid paper reverse contract. It does not use unrestricted Sigma1 completeness without a supplied execution witness.

The required forward condition is precise: every supplied ordinary Q refutation p must, in B, yield a funded K <= (|p|+2)^b and a description of at most log2 K bits that outputs a proof of this fixed sentence within K steps. A polynomially bounded entire phase then finds it, so no efficient selector for that description is required. Conversely, calibration plus the explicit phase header and Parikh supplies such a bounded successful phase.

No proof of that condition is present. Hardcoding p needs order |p| description bits and therefore an exponentially late phase. A short exhaustive-search program has no established small time bound. These are different failures of the two resources that the criterion charges.

## Why the short-certificate exclusion does not yet apply

Under an assumed calibration, the Loeb argument converts a supplied proof w of nonhalting to a B refutation. It measures size in |w|, which here can be polynomial in elapsed time. It does not make the numerical w small.

The short description and binary clock are not automatically a bounded independent certificate of success. Checking them may require the full K-bit output and K-step computation. The code for those objects is not uniformly available from a number of only O(log K) bits in B. One cannot apply the prior short-certificate theorem until that extra small-core soundness predicate is actually exhibited.

This leaves the schedule outside the presently proved dense-numerical-enumeration exclusions. It does not establish coverage. The examples of long tautology proofs only demonstrate the numerical-size distinction; they are not proofs of the required self-referential sentence.

## Relation to compact beta histories

Changing the intermediate run representation does not by itself improve this status. If a small beta code witnesses a successful phase, the target still demands a B-proof that a corresponding full literal accepting history exists. For the reviewed zipper codec this conversion requires the unresolved polynomial-bit duration bound. For a different configuration codec a separate comparison theorem must be proved.

For ordinary dense proof enumeration with a genuinely short independent refutation certificate, verified beta calibration plus verified literal conversion would contradict the existing scoped no-go. At least one of those two ingredients would have to fail. For the structured long-output schedule no such independent short certificate has been established, so this conditional exclusion does not settle it.

## Status

Accepted as a candidate algorithm and a conditional reverse/coverage analysis. The exact fixed-point index, binary transition table, extraction proof and forward ordinary-Q coverage theorem are not materialized. No arbitrary-state Q-calibrated machine is obtained by this note.
