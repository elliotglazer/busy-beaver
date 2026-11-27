# Nonconstructive consistency calibration and blank search

27 November 2026. Additive research note. This does not change the frozen supplied-proof compiler, the ordinary Q predicate, or the required literal machine histories. The conclusions below are paper arguments; no new machine or state count is claimed.

## Exact setting

B is I-Delta0+Omega1. Use precisely the conservative finite-language presentation B# in ../q218-review-20261127/B-PRESENTATION.md: ordinary unrestricted formulas, shared sequences of sequents with cuts, binary variable indices, and the full bounded-induction scheme. It is the full S2/T2 presentation, not S1_2 alone and not a finite list of axioms.

Ref_B(r) means that r is an ordinary proof of the empty sequent in this presentation. Its axiom test recognizes the full induction schema syntactically; it does not evaluate induction formulas. The campaign's unchanged Ref_G(Q,p) is the ordinary shared-line Hilbert refutation predicate. The cut-preserving presentation comparison is the dependency stated in DIRECT-B-REVERSE-REPAIR.md, not a comparison with bounded-rank, cut-free, Herbrand, tree-like or externally interpreted consistency.

Both proof checks have polynomial-time explicit syntax verifiers. In B# they have bounded verification matrices, using bit extraction and polynomial-bit bounded computation tables if needed. Totality of those fixed polynomial-time verification procedures is already available in B#; no arbitrary proof search is included. If a verification table is represented by an extra witness, its polynomial-bit bound is fixed before it is bounded-quantified into the matrix.

For a fixed deterministic binary machine M on blank tape, FH_M(D,t) is the exact literal flat accepting-history predicate: D explicitly records the successive configurations, the initial blank configuration, every transition and the final halt. It is bounded in B#. Our encoding has t <= c(|D|+1) for a fixed constant c, because it explicitly records every time step. No compressed circuit, run-length macro, ordinal notation or existence of an unencoded run is substituted.

Write H_M for exists D,t FH_M(D,t), and |x| for binary bit length. The desired calibration includes

    B |- Ref_G(Q,p) -> H_M.                         (Forward)

The accepted ordinary comparison is

    B |- Con_G(Q) -> Con_B,
    hence B |- Ref_B(r) -> exists p Ref_G(Q,p).      (Comparison)

The second line is classical contraposition plus quantifier logic. It does not name or compute p.

## Why Parikh gives polynomial bit bounds here

Background dependency: Buss, First-Order Proof Theory of Arithmetic, Theorem 1.2.7.1, bounds an existential witness by a term when the verification matrix is bounded and the theory has a bounded axiomatization. B# satisfies this condition: each bounded-induction instance can be written using a proposed induction endpoint as a universal closure of a bounded matrix. Section 1.3.1 explains that fixed terms formed with arithmetic and omega1 have polynomial growth in input bit lengths. The smash-language presentation has the same property. See:

https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=9
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=20

For clarity, apply the theorem only after replacing a conditional existential by an unconditional one with a dummy witness on the false-antecedent branch. For example use

    exists p [ (not Ref_B(r) and p=0) or Ref_G(Q,p) ].

For a pair D,t, use a fixed bounded pairing/projection convention and a dummy tuple. All verification quantifiers remain bounded. Parikh gives a numerical term b(r); the growth of this fixed term gives |b(r)| <= C(|r|+1)^d for fixed standard C,d. This is a polynomial bound on witness BIT LENGTH, not on the numerical value of the witness.

For ordinary refutations the consequence is

    B |- Ref_B(r) ->
         exists p [ Ref_G(Q,p) and |p| <= C(|r|+1)^d ].      (1)

It is only a bound on the length of some contradictory proof. It is neither a polynomial-time printer nor a simulation of arbitrary B theorems by Q.

Compose Comparison with Forward first, and apply Parikh directly to the resulting flat-history existential. This gives fixed C_M,d_M such that

    B |- Ref_B(r) ->
         exists D,t [ FH_M(D,t) and t <= C_M(|r|+1)^d_M ].  (2)

The time bound follows from the polynomial bit bound on D and the explicit-history inequality t <= c(|D|+1). It does not require selecting or first printing the Q proof in (1). The same reasoning applies with an ordinary refutation of any fixed theory whose refutability B proves implies ordinary Q refutability.

The usual numeric functions make this accounting concrete: addition and multiplication have additive bit-length bounds; smash or omega1 has a product bound in input bit lengths. A fixed finite nesting therefore produces a fixed polynomial in input bit lengths. Allowing arbitrary nesting as part of an input would not be the same argument.

## A new scoped exclusion: a too-short B certificate

Assume externally that B is consistent, with its standard ordinary proof presentation and the usual second incompleteness theorem. Suppose a proposed M satisfies Forward and, for fixed standard C,d, B also proves

    FH_M(D,t) ->
      exists s [ Ref_B(s) and
                 |s| <= C( log2(t+2)+1 )^d ].              (Short reverse)

The logarithm may equivalently be binary length of t+1, with an adjusted constant. This is a bound on the total BIT LENGTH of the ordinary B refutation, not on its numerical code or merely its formula depth.

Then these assumptions are incompatible.

Proof inside B, except for the final finite external check:

1. Given any Ref_B(r), bounded minimization chooses the least numerical refutation r0 <= r. The predicate is bounded in B#, so full bounded induction suffices. Numerical leastness implies that no refutation has smaller bit length than r0.

2. Put n=|r0|. By (2), there is an accepting flat history with t <= C_M(n+1)^d_M.

3. Short reverse gives a B refutation s with

       |s| <= C'(log2(n+2)+1)^d

   for a fixed C'. Beyond a fixed standard threshold N this is strictly less than n. The elementary eventual inequality for these fixed coefficients/exponents is provable in B. It contradicts minimality of r0.

4. Thus B proves that the existence of any B refutation implies a B refutation with at most N bits. By external consistency, every one of these finitely many standard codes fails the ordinary checker. B proves that finite closed fact. The huge but fixed bound 2^N needs no uniform exponentiation axiom.

5. B would therefore prove Con_B, contrary to ordinary Goedel II.

No witness extractor was used in steps 2 or 3. The proof also covers any fixed reverse length bound g(t) for which B proves g(C_M(n+1)^d_M)<n eventually. Polylogarithmic g is a uniform sufficient case. A generic polynomial-in-t reverse printer is NOT excluded.

This exclusion does not show that every blank machine is impossible. It uses the specific short-certificate premise. It imposes no general restriction on formula rank, number of variables, DAG sharing, or quantifier depth.

## Consequence for dense certificate enumeration

Consider a replacement for ordinary-Q search that enumerates numerical certificate codes c and, by time t, can only accept codes c <= (t+1)^a for a fixed a. Suppose B proves that accepting such a certificate yields some ordinary B refutation of bit length <= A(|c|+1)^b, for fixed A,b. The reverse may be existential rather than executable.

Since |c|=O(log(t+2)), this architecture satisfies Short reverse. It therefore cannot satisfy Forward under the preceding consistency assumptions.

This includes straightforward dense numerical enumeration of explicit P_flatFour packets: the accepted direct native-to-B syntactic compiler has a fixed polynomial output-bit bound. The existential B-to-Q comparison does not rescue dense enumeration. The argument does not cover a search which can construct a polynomial-in-t-bit certificate whose numerical value is exponentially large in t, or a different certificate interface lacking this short B-refutation guarantee.

The relevant constraint is total accepting-certificate size, not the mere presence of short object addresses. A short root naming a large paid global dictionary is not a short full B certificate unless the entire dictionary and its proof support can also be translated within the stated bound.

## A genuinely broader target remains available

The accepted native-to-B translation uses one fixed finite bank of ordinary B proofs of the CADJ model facts, equality facts and aliases, plus logical proof templates. Let T be the fixed finite subset of B's nonlogical axioms used in that bank, adding the fixed Q axioms if necessary. No finite axiomatization of B is asserted.

The same explicit decoder then prints ordinary T refutations. Combined with the frozen ordinary-Q-to-flatFour supplied-proof compiler,

    B |- Ref_G(Q,p) -> exists r Ref_T(r),

with a feasible supplied-proof construction. In the other direction, T-proof inclusion into B and Comparison give

    B |- Ref_T(r) -> exists p Ref_G(Q,p).

Thus B proves Con_T iff Con_G(Q), on the same ordinary presentation dependencies. The return to Q may remain existential.

Consequently an actual search may target a certificate system whose accepting output has a polynomial-size ordinary T or B proof, without supplying a polynomial-time ordinary-Q printer. The Horn-domain criterion with a feasible ordinary-Q replay is sufficient but stronger than this permitted interface. For the direct native decoder, all variable-only logical instantiations lie outside the fixed model bank; the bank can contribute a fixed stock of term templates. This observation is not a claimed variable-only normal form for ordinary Q.

There is presently no p-independent blank-search procedure with the required polynomial conditional accepting-time bound for this broader interface. Dense enumeration is excluded above. Producing a feasible supplied-proof translation or a finite term-template stock alone does not establish that bound. No new physical transition table or state count follows from this note.

## Avoiding a misleading finite-consistency argument

Polynomially long proofs of finite consistency are not, by themselves, a contradiction. For finitely axiomatized sequential theories, Pudlak's Theorem 4.8 gives a polynomial-time sequence of proofs of their own finite consistency statements, with syntactic validity uniformly provable in S1_2. Such a generator prints proofs; it does not decide their conclusions or find a contradiction witness. The theorem is therefore not a blank refutation-search algorithm and is not an exclusion of polynomial certificate sizes.

Pavel Pudlak, Reflection principles, propositional proof systems, and theories, section 4.3:
https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf#page=23

This paragraph does not assert that the particular finite T above has been equipped with the sequentiality hypothesis.

## Source bindings and review status

B-PRESENTATION.md and DIRECT-B-REVERSE-REPAIR.md in the sibling review directory fix the ordinary presentation and comparison dependencies. The latter is pinned at SHA256 ca5fa3c920ab9bf28fb990d2c8cfc1f0a53a7155805d0e94366a3c8075d97b1c.

The independent reviewer checked the bounded matrices, the composition-first Parikh use and the minimal-refutation argument in messages before this note was saved. A file-bound review is requested separately. This note does not amend the accepted scheduler, probe, current-result or previous search notes.
