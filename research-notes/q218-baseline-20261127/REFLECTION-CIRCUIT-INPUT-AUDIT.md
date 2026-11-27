# Reflection certificates and uniform circuits do not supply their input witness

Date: 2026-11-27. A new construction attempt for the ordinary Q / full B / literal-history goal. No previous source is edited.

## Candidate tested

Use the ordinary consistency comparison to obtain a fixed efficient proof transformation. Generate its circuit at each input length from a short uniform description. Search or reflect proofs of the circuit's correctness, hoping that this replaces enumeration of ordinary refutations.

The circuit family does exist at the conventional level. The proposed shortcut fails because its correctness is conditional on an unknown input already being a refutation. A circuit with free input wires is not a closed generator of a refutation. This is a defect of this particular shortcut, not a proof that every reflection-based search is impossible.

## What the existing comparison actually produces

The pinned WITNESSED-ORDINARY-Q-REVERSE.md obtains a fixed FP selector f in the source proof formats:

    S1_2 proves Ref_source(S2,r) implies Ref_source(Q,f(r)).

This uses Buss section 4.3.1, Parikh bounding and S1_2 witnessing. Composition with the existing B-correct ordinary syntax transports gives the corresponding supplied-proof transformation. Its numerical selector program has not been extracted.

Fix any actual polynomial-time program computing this f, with time bound T(n). The standard direct circuit construction is explicit: make one layer for every time up to T(n), one block for every possible work-tape position within that time bound, and constant-size gates for each local deterministic transition. Pad halted computations by an idle state. A loose O(T(n)^2) gate bound suffices. A fixed algorithm prints these layers from unary n.

Thus the circuit C_n has polynomial printed size, and the description 'run this fixed circuit compiler on the number n' has O(log(n+2)) bits. B can verify the layer invariant when the polynomial-sized work data are funded by an input word of length n. There is no uniform assumption that all exponentially large words exist from n alone.

But C_n still has n input wires representing r. Its verified conclusion is

    for every r of length at most n,
        Ref_source(S2,r) implies Ref_source(Q,C_n(r)).

There is no supplied assignment to those n wires. Hardwiring a particular r ordinarily includes its n bits. The theorem does not assert that some valid input has a short time-bounded description, nor that the same output works for every input.

This distinction remains even if C_n and a short propositional correctness certificate are generated efficiently. A correct transformation of witnesses does not assert the existence of any witness.

Primary source for the comparison and witnessing interfaces:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
Sections 4.3.1, 1.2.7.1 and 3.2.2. The exact prior binding and evidence limits are in ORDINARY-CONSISTENCY-COMPARISON-AUDIT.md.

## Concrete simpler emitter in the exact G syntax

The same issue is already visible without the unextracted selector f.

Fix any target formula A, for example the chosen arithmetic sentence N asserting literal nonhalting of a proposed machine. Given a G refutation with l rows and last conclusion False, append exactly these two rows:

    row l:   False implies A      by EF
    row l+1: A                    by MP, major=l, minor=l-1.

Increase the stored row count by two and retain every earlier field and reference. For a numerical G_gamma packet, decode it, append these rows, and repack. The fixed target A contributes a fixed constant. This is a polynomial-time supplied-proof operation E_A and B proves

    Ref_(G_gamma)(Q,p) implies Prf_(G_gamma)(Q,E_A(p),A).

Inclusion turns its output into an ordinary B proof if wanted. This transformation is considerably simpler than the consistency comparison. A uniform circuit for E_A is therefore not the missing difficulty.

The new check_explosion_circuit_interface.py independently submitted these exact EF/MP rows to the archived rule checker for 64 combinations of previous-row counts and target formulas. They passed. The earlier False root is explicitly hypothetical; no Q refutation is produced by this test.

This emitter still needs the bits of p. Replacing p by n, by an unassigned circuit input, or by the code of E_A changes its meaning and does not give a valid proof of A.

## Testing a reflection wrapper

Let V_n(x) be the bounded ordinary-refutation verifier circuit, and let W_n(x) check that the transformed output E_A(x) proves A. The natural correctness formula is

    Phi_n := for every n-bit x, V_n(x) implies W_n(x).

The displayed quantifier here describes the family of propositional input variables. A correctness certificate proves the implication for all assignments; it does not exhibit an assignment satisfying V_n.

Consider three concrete acceptance rules.

1. Halt upon finding a proof of Phi_n.

This is wrong. Phi_n expresses a valid syntactic proof transformation independently of whether Q has a contradiction. At the smallest input lengths no valid refutation is even syntactically possible, so a corresponding conditional correctness certificate is trivial. Accepting it would halt without a Q refutation. This rule confuses correctness of a witness processor with existence of its input.

2. Halt upon finding a correctness certificate and an assignment x with V_n(x)=1.

This is sound, but x is precisely an ordinary Q refutation in the chosen encoding. Searching its n input bits is the unresolved search task. The comparison circuit has not reduced it.

3. Halt on a proof asserting that some such x exists, without extracting x.

An arbitrary full-B proof of that existential assertion is not the assertion itself. Ordinary consistency does not supply unrestricted Sigma_1 reflection. The earlier S1_2 witnessing argument applies to its particular fixed supplied-proof implication and bounded predicates; it is not FP witness extraction from arbitrary full-B proofs. If a suitable fixed weak theory proves a particular bounded existence theorem with a usable witness extractor, that extractor still has to be specified, bounded, and shown to find the required x.

Reflecting the particular correctness theorem Phi_n itself is harmless but useless for this purpose: even its truth still leaves the antecedent V_n(x) unfulfilled.

These failures do not require a conjectured lower bound. They identify the missing input or the invalid acceptance condition in the actual proposed wrapper.

## Implicit proofs and dense enumeration of reflection certificates

A different proposal is to let a compact circuit describe a complete long proof with target A, rather than a proof processor with free refutation inputs. A certificate d might assert that all of its generated proof rows are locally valid.

There are two separate questions:

- Does the chosen bounded certificate predicate Cert(c,d) imply in B that an ordinary proof of A exists?
- Can the blank schedule obtain such a certificate quickly from the existence of an arbitrary ordinary Q refutation?

If the first question is answered positively and A=N is the machine's own nonhalting sentence, the hypothetical calibration plus the ordinary Loeb argument makes Cert an independently B-sound inconsistency certificate. A dense numerical schedule with the combined certificate code at most poly(t) is then excluded by the already proved short-certificate argument. The conclusion uses the bounded local certificate and its B soundness, not the mere word 'implicit'.

If the long expansion or its execution must be supplied as part of the certificate, its bitlength may be polynomial in t instead of logarithmic in t. Then that particular exclusion no longer follows. But the large witness has not disappeared.

If local soundness is justified only externally, or only under a reflection principle stronger than B, the original internal target has not been established. In particular a succinct proof representation does not automatically give B the code of its exponentially long expansion.

This is a scoped application of the existing obstruction to a specific reflection-certificate architecture. It does not exclude arbitrary proof systems, arbitrary long-output schedules or arbitrary calibrated machines.

## Exact remaining construction problem

A useful positive result would have to provide an input-free, time-bounded generator for some valid proof, or a locally B-sound root certificate whose deterministic generation is guaranteed by the relevant consistency assumption. The ordinary comparison provides neither merely by having a uniform circuit description.

For the concrete long-output schedule in STRUCTURED-LONG-OUTPUT-SEARCH.md, one needs a successful description of logarithmic length AND a polynomially bounded run. The function f and the explosion emitter have short descriptions, but their missing proof input cannot be hidden inside those descriptions. A constant-size program that searches for the first contradiction also does not give the required time bound.

No lower bound on every possible refutation's description length is claimed. An alternate useful witness might be compressible. The result of this attempt is only that the existing comparison theorem and its correctness reflection do not prove that stronger property.

## Files and evidence

- WITNESSED-ORDINARY-Q-REVERSE.md, SHA256 73c4b9eaea69b8371ad1f474b7877743faa162c5fe5175290d9a7de1b2709a0d.
- ORDINARY-CONSISTENCY-COMPARISON-AUDIT.md, SHA256 dfdbf185b1d5d2ad7f2b750fbc641b705ce03733aa763071fb8bab1718698e9f.
- STRUCTURED-LONG-OUTPUT-SEARCH.md, SHA256 7e8ab24552fb77f989319b255f127d5a51cb4df68671e068be6f51ee221b17e8.
- New check_explosion_circuit_interface.py, SHA256 521bb7f140efd06576bae3046ed86402a47ae879a5d28569d58a58143b1077f8.
- New explosion-circuit-interface-checks.json records PASS on 64 local extension interfaces.
- Archived ordinary-q-flat-verifier.py, SHA256 25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284.

The checks certify only the two local new rows under their stated earlier-False interface. No uniform circuit has been physically compiled here, no existential input was found, and no binary table or full B calibration was produced.
