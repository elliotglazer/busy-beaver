# A concrete long-output proof-search schedule

Date: 2026-11-27. Additive construction test for the uncapped Q goal. No Git changes, old source edits, or claim of a calibrated machine.

## Candidate algorithm

Fix a usual finite binary-program universal simulator U and an ordinary full-B proof verifier. For a numerical program index e let N_e be the sentence saying that the binary blank machine with index e has no complete literal accepting history. The target uses the same explicit-history predicate as the campaign.

Consider the following algorithm with parameter e.

    For k = 0,1,2,...:
        K := 2^k
        For every binary program description d of length at most k:
            Run U(d, unary K) for at most K simulated steps.
            If it finishes with output w:
                Check whether w is an ordinary B proof of N_e.
                If yes, halt.

The unary K tape is actual tape data. It is not assumed to exist for every numerical K inside B without a supplied size bound. A fixed-point construction can make e the index of the search itself. This describes a concrete effective machine family, but neither the binary transition table nor the exact fixed-point index/compiler equations have been emitted. The analysis below is therefore an algorithm-level construction and an implementation contract.

Reset each simulated run and keep a simple bounded simulator. There are fewer than 2K descriptions, and each emits at most K bits. A slow single-tape universal simulation costs at most a fixed polynomial in K. An ordinary full-B verifier also has a fixed polynomial cost in its K-bit input. Consequently a complete phase, including resetting work tapes, has time and space at most C(K+1)^a for fixed C,a. All phases through K have the same polynomial bound after increasing C,a. This is a deterministic schedule.

## Reverse implication

Suppose a particular binary implementation satisfies the described extraction invariant in B: an accepting full history D supplies an ordinary B proof w of its own N.

From D, B can also construct an ordinary B proof of H, its existential full-history assertion. The construction first proves the supplied bounded local history predicate for D using ordinary proof-checking/Delta-b-1 introspection, then introduces the existential quantifier. The complete history is part of the input, so its polynomial-size proof construction is funded by |D|. This does not invoke unrestricted Sigma_1 completeness.

Combine the proof of H with w, which proves not H. This yields an ordinary B refutation. The accepted internal ordinary comparison then gives existence of an ordinary Q refutation. Thus the required implementation invariant supplies

    B proves H implies not Con_G(Q).

This reverse argument requires no assumed calibration and does not use the new Loeb shortcut. It uses the full execution. The generic lemma is available for any self-proof-search implementation satisfying the extraction invariant. Its instantiation to a literal transition table still needs the unmaterialized implementation binding.

## What would establish the forward implication

Write n=|p| for an arbitrary ordinary Q refutation p. A sufficient bounded generator property is that there is one fixed standard b such that B proves, for every such p, existence of a funded phase K satisfying

    K is a power of two and K <= (n+2)^b;
    some description d has length <= log_2 K;
    U(d, unary K) finishes within K steps;
    its output is an ordinary B proof of N.

A complete simulation witness may be included. Its polynomially many bits are funded by a fixed Omega1 iterate of p because K is polynomial in n. The whole phase can then be constructed in B, and the specified successful branch guarantees acceptance. An existential description is sufficient; B need not select it in polynomial time, since the phase enumerates all its polynomially many possibilities.

For this particular schedule, the analogous bounded generator property is also forced by a successful calibration: Parikh bounds a full accepting run polynomially in n, and extraction identifies its phase and the description that succeeded. This exact criterion is recorded to test the candidate, not presented as a solution.

No proof of this property is known here. Ordinary explosion gives a short proof of N from a supplied refutation, but a program which prints that result by hardcoding p has description length proportional to n. The phase admitting that description has K exponential in n. A constant-size program which simply searches for the first contradiction has a short description, but no established polynomial time bound. Both description length and running time must be controlled.

The plain description complexity of a first contradiction is therefore irrelevant by itself. Even a constant-size exhaustive-search program may run too long. The appropriate resource is a short description with a polynomially bounded successful run.

## Why the earlier dense-search exclusion does not settle this schedule

Under a hypothetical calibration, the Loeb argument gives an independent B-refutation constructor from a supplied proof w of N. It has polynomial output length in |w|. Here |w| can be order K, while the numerical value of w can be exponential in K. The resulting B refutation need not be shorter than the refutation p that started the forward argument.

The scheduling index d is short, but it is not by itself a bounded independent certificate that a valid explicit proof w was emitted. Its verification can require the full K-step simulation, the K-bit output, and the actual unary K input. Replacing those with a presumed small certificate is precisely the unproved step. B does not obtain the exponential numerical code of a K-bit word uniformly from the small binary code of K.

Thus the established short-certificate theorem does not exclude this portfolio without an additional small-core extraction theorem. The theorem still excludes a subfamily if B can independently certify success from a core c of O(log K) bits and reconstruct a proof of N with only polynomial growth in |c|. Inserting dummy lines or using a padded output format alone does not avoid that case.

The existence of the entire portfolio's forward theorem would also have the already-reviewed strong-proof-system simulation consequence. No inconsistency between that conditional consequence and the present analysis is asserted.

## Checked example: long outputs from a fixed recipe

The new executable structured_long_proof_demo.py uses one fixed recipe to generate five-line ordinary G proofs of A_d implies A_d, where A_d is an implication chain of depth d. These are genuine ordinary Q proof prefixes. They do not prove N and are not inconsistent-theory witnesses.

Their literal field count and packed G_gamma length grow linearly in d, while a simple generator has polynomial runtime in d and constant program text. A binary description of d has logarithmic length; a unary d input supplies the actual output budget. The numerical proof code therefore grows exponentially in d, disproving any inference that a proof generated by a short description must have numerical value polynomial in its generation time.

The archived G verifier accepted every tested output after G_gamma packing and unpacking. Selected results:

| depth d | field count | packed proof bits | verifier work counter |
| --- | --- | --- | --- |
| 0 | 112 | 406 | 218 |
| 16 | 1584 | 4910 | 3162 |
| 64 | 6000 | 18202 | 11994 |
| 128 | 11888 | 35888 | 23770 |

The verifier work counter is instrumentation of that source, not literal binary-TM steps. Its temporary test limits were raised to accommodate the examples; no cap was added to the mathematical proof predicate.

Source pins:
- structured_long_proof_demo.py: 84aa9711241f8fef3eb137143531f21567cdf42637346da1add299db8451d106.
- ordinary_q_gamma_codec.py: 8b91cb3fdc267bf2e39c1adf0d36a5cc0fd750c5ee17a52e7823a839857fd738.
- archived ordinary-q-flat-verifier.py: 25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284.
- The full finite receipt is structured-long-proof-checks.json in this folder.

## Status

This is a concrete candidate schedule with polynomial funded phases and a precise reverse-extraction contract. It genuinely permits long explicit outputs early. Its forward ordinary-Q coverage theorem remains unproved. No transition table has been emitted, no full B calibration has been established, and no state-count result is claimed.

The exercise narrows the role of self-reference: it supplies a workable acceptance test and reverse inconsistency argument, but supplies neither the missing time-bounded proof generator nor a universal exclusion of such generators.
