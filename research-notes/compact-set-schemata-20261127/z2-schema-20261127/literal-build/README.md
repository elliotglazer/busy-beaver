# Z₂ literal baseline

**1,366 working states, 2,732 binary transition rows, one separate halt.** Start blank in state 0 with the two-way tape. The literal rows use state, read bit, write bit, direction, next state. Halt is state 1366. There is no work-order modification or remote push in the donor trees. The literal table is [fused.tm](driver/fused.tm), SHA-256 **0d57db9f7bf811136b34016811935120d222f9c1a7c006bc4946209aace27d4b**.

## Theory and schema binding

The machine seeks Th(F) over 38 unchanged generic Horn rules implementing ordinary first-order implication, falsity, quantification, syntactic well-formedness, freshness, substitution, equality, membership congruence, MP and generalization. There are exactly three nonlogical rule heads: extensionality, the closed pair-domain sentence, and full ordinary Separation. All six unrelated Z axiom rows were removed (empty set, pairing, union, powerset, infinity and foundation). The new local pair-domain sentence asserts the existence of c containing x with x∉x and closed under exact unordered pairs. The bound axiom is an ordinary closed first-order sentence. The separately proved [membership interpretation](../MEMBERSHIP.md) transfers refutations of this theory to and from the ordinary effective two-sorted Z₂, including impredicative and parameterized comprehension.

The native open Separation row uses names x,y,z for element, witness and bound, and parameter a for its arbitrary formula. Its guard is N(x),N(y),N(z),W(a), x≠y, x≠z, y≠z and NF(y,a). The two pairwise constraints involving z do not restrict Separation: choose distinct schematic variable names before instantiation and use ordinary closure and specialization for any identification of external parameters. The bound z can occur freely in a. No distinction of the denoted objects is asserted by these syntactic name tests. The generalization rule supplies universal closure of the open bound and remaining free parameters. Eigenvariable freshness is inherited from the donor's checked formula recursion. The [binding checker](driver/check_binding.py) independently decodes the previously measured 324-bit schema, expands its connectives, compares the three actual native head trees under name changes, verifies all side guards, and checks that dropping the freshness or a name-distinction premise disagrees with the required rule record.

## Measurements and checks

| Item | Result |
|---|---:|
| Mathematical membership frontend | 324 bits, padded to 41 bytes |
| Different two-sort pairing frontend | 176 bits, 22 bytes |
| Actual encoded machine calculus | 41 records, 4,745 ROM bits |
| Stack VM after code generation | 97 instructions, 11 stacks, 4,757 initial cells |
| Unfolded prequotient binary machine | 1,900 working states |
| Literal quotient | 1,366 working states |
| Raw read-symbol obligations checked | 2,761 |
| Blank loader replay | 45,475,497 literal steps |
| Emit / return / local core cases | 299 / 189 / 816 |
| Corrupted first write bit | Rejected |

The copied bytecode stage decodes every serialized prefix/unary opcode record back to its expanded primitive string before accepting the image. The local calibration checks scratch paths, fused returns, bounded four-symbol core neighborhoods, and the unique marked halt arm. The Python quotient checker compares each marked raw row with the literal image including write, move and next-state class, validates all 2,732 target rows, and requires every target state to be represented. It deliberately does not require unreachable raw arms to agree. The corruption test reruns this checker on a changed actual write. See [VM receipt](driver/vm-image.json), [literal and schema receipt](driver/baseline-receipt.json), [quotient map](driver/fused.json), and [dependency hashes](imports.json).

## Proof status

At paper level the intended result is halting iff an ordinary Z₂ refutation exists. The rule binding is specific to this table. The ordinary consistency equivalence comes from the two primitive-recursive proof interpretations in MEMBERSHIP.md and SCHEMA.md. Ground recognition and completeness of the proof-search encoding, proof-word enumeration, and generic VM/stack realization are inherited from the Z compiler and need the same generic correctness argument instantiated with the new concrete records. Formally, every Horn axiom source leaf in the derivation of Th(F) either encodes a syntax/local logical rule of the original presentation or one of the three checked new theory leaves. Conversely each ordinary proof has a Horn derivation by structural syntax, equality and substitution induction. Convert that finite tree to the accepted proof word using the donor's generic proof-word compiler; the bytecode image serializes precisely its heads/premises and target. The blank-loader and allowable-row quotient checks then preserve acceptance. These are relative paper proof claims with executable instance checks, not a fresh end-to-end PRA formalization, universality proof of the VM by mere testing, or established numerical Busy Beaver value. Specific constants for the 95-instruction Z1480 program must not be transplanted unchanged to the new 97-instruction image. Independent formal review of the full generated-machine transfer remains open.

## Reproduce

From the driver directory run:

    node export-rules.mjs
    node fused-fold.mjs
    python check_binding.py

The compiler dependencies are copied locally under their original relative layout and hashed in imports.json. The first build uses the deterministic seed-zero fold. No hill-climb or claim of a best possible quotient is part of this baseline.
