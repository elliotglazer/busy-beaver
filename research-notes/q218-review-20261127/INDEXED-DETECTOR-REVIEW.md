# Binary-indexed conditional construction and an explicit root certificate

Date: 2026-11-27. Independent additive paper review and corollary.

Reviewed source: ../q218-interface-20261127/INDEXED-DETECTOR-AUDIT.md, 8519 bytes, SHA256 b823d612f1feffb752ed139552145adcd6d3989048ffc299a51f2ea071df93bb. Read and independently hashed from disk. The constructive arithmetic argument is accepted below. The optional Book/oracle comparison is not independently recertified by this note and is not needed for the construction.

## The exact hypothesis is stronger than an external complexity equality

Keep B = IΔ0+Ω1, the same ordinary Q refutation verifier, and full literal histories. Let U be the specified universal nondeterministic bounded acceptance problem. Its binary input w encodes a machine, an input and a binary time limit K. A U witness is an actual full accepting branch, not an external assertion that one exists.

Supply a particular deterministic solver S with a syntactic clock 2^{d(|w|+1)} for a fixed standard d. In addition, supply a B proof of correctness on every w with a capacity witness z satisfying |z|≥2^{|w|}. The formula must use the very same U branch predicate and the literal S-run predicate, with fixed polynomial resource bounds in |z|. S computes from w alone; z is a parameter of the formal correctness theorem.

The existence of 2^{|w|} as a number is available from the length/smash language. The existence of a number z with that many BITS is not asserted for arbitrary w. This distinction is essential. Bare external E=NE provides no internal correctness proof for a selected solver and is not sufficient for the conclusion as stated.

## Checking the actual machine construction

Fix N_Q: on binary n it guesses at most n bits, checks their exact ordinary proof framing and every rule, and accepts only a refutation ending in False. A fixed polynomial K_n bounds all its steps. No cut restriction or compressed proof syntax is introduced.

The input w_n=(N_Q,bin(n),bin(K_n)) has O(log(n+2)) bits. Consequently S runs in polynomial time in n+2. A quadratic full rectangular history of this run still has polynomial length. At n=|x|, fixed smash iterations on x provide all required code capacities, including a z whose bitlength exceeds 2^{|w_n|}. The nondeterministic branch constructed from a supplied p with |p|≤n and Ref_Q(p) also fits these capacities.

The blank program maintains a unary stage counter, computes w_n, runs the fixed clocked S, halts on YES and increments on NO. The sum of the first n+1 polynomial stage costs is another fixed polynomial in n+2. Ordinary compilation to a deterministic binary single-tape program preserves a polynomial bound; its complete accepting trace is then a feasible object relative to a supplied x with |x|=n. If an earlier stage accepts, the constructed prefix ends at that first halt.

For the forward implication take n=|p| for a supplied ordinary refutation. The explicit guessed branch gives U(w_n), so the assumed B theorem forces YES by this stage. For the reverse implication, a supplied accepting blank-program trace supplies the stage and its unary capacity. The same theorem supplies a U branch, whose literal guessed field is an ordinary Q refutation. This pays both directions with actual codes inside B.

No table for a suitable S is presently known in this research. This is a concrete conditional construction, not a constructed calibrated machine.

## Explicit root-only certificate corollary

The same hypothesis supplies a particularly simple certificate interface, requiring no separate model or bounded-rank truth definition.

For a numerical n and finite word c, define V(n,c) as follows:

1. Parse an explicit unary header of exactly n ones and a delimiter. Reject malformed framing before running loops controlled by any claimed numeric field.
2. Recompute the fixed word w_n from that header length.
3. Check that the rest of c is a complete deterministic literal S history, beginning with w_n and ending at the first halt with output NO.

The verifier runs in polynomial time in |c|+|n|. The header guarantees n≤|c| even when S happens to stop much sooner than n steps. Thus a supplied c funds the B proof and any polynomial-size auxiliary codes. A binary n field alone would not justify this point.

B proves the local implication

    V(n,c) → ¬∃p (|p|≤n ∧ Ref_Q(p)).

Indeed such a p supplies an N_Q accepting branch within K_n, whence the solver-correctness theorem gives a YES computation on w_n. Determinism contradicts the supplied NO computation. The capacity z is constructed from c, using its unary header; no unbounded sequence-totality principle is invoked.

Define the polynomial-time unary generator F by running S on w_n, recording its entire literal trace, and outputting the unary header followed by that trace. F is total because the S clock is part of the supplied algorithm. If S answers YES, F still outputs the trace, but it fails V. This is intentional.

B+Con_G(Q) proves, in the funded form for every x,

    V(|x|, F(1^{|x|})).

The uniform clock and explicit trace construction give the output code. Solver soundness shows that YES would provide an ordinary Q refutation; Con_G(Q) therefore forces NO. This establishes successful certificate generation only in the intended augmented theory, while certificate soundness was proved in B alone.

This corollary meets the conditional root-certificate interface without silently turning arithmetic proof codes into truth certificates. Its sole new input beyond the fixed coding/compilation lemmas is the particular solver S together with its capacity-relative B correctness proof. Finding that input remains the substantive missing lemma.

## Cross-check against the short-certificate exclusion

The certificate has at least n literal bits, and generally polynomially many. Its numerical value can therefore be exponential in the stage n. The old exclusion required an independently sound certificate with numerical value polynomial in the accepting time, hence only logarithmically many bits. This construction makes no such assertion and does not contradict that exclusion.

Separately reviewed: ../q218-baseline-20261127/SELF-REFERENCE-SCHEDULE-AUDIT.md, SHA256 c9a14940f47e056a658d47e757ac26aa8dd68afcada4fa8460b62437f6429e8a. Its fixed-Gödel-sentence transformation and S1_2 witness-selector strengthening are accepted. The selector follows only after bounding the dummy-branch supplied-proof statement with Parikh; the proof verifiers are Δb1 and S1_2 witnessing applies. This establishes a fixed metatheoretic polynomial selector, not a delivered executable. Its padding exclusion correctly measures polynomial growth in the BIT length of a small core. These facts leave the solver-based conditional construction unaffected.