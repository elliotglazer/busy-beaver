# Independent calibration and witnessed reverse review

27 November 2026. Additive paper review. The v6, clause and shallow snapshots are unchanged.

## Exact reviewed sources

- ../q218-baseline-20261127/NONCONSTRUCTIVE-CALIBRATION.md, SHA256 a8e352f93f9a6598081f3a781a9178c3a40868c2b98e9233b493d78a371a91ba.
- ../q218-baseline-20261127/WITNESSED-ORDINARY-Q-REVERSE.md, SHA256 73c4b9eaea69b8371ad1f474b7877743faa162c5fe5175290d9a7de1b2709a0d.
- DIRECT-B-REVERSE-REPAIR.md, accepted SHA256 ca5fa3c920ab9bf28fb990d2c8cfc1f0a53a7155805d0e94366a3c8075d97b1c.
- B-PRESENTATION.md, SHA256 531fa11897e6b8a61bce8f93c037435ab77b7b8ae3dc9ee0686de33db63a3372.

The target is unchanged: ordinary unrestricted Q refutations, explicit syntax and shared proof lines, B=I-Delta0+Omega1, and literal flat histories of a fixed deterministic binary machine. B has a conservative finite language, not a finite axiom list.

## Source facts checked

[Buss, First-Order Proof Theory of Arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf), section2.1.1, printed114-116, specifies finite-alphabet strings, binary variable names and earlier-sequent proof reuse, and gives Delta-b-1 proof predicates in S1_2 for polynomial schematic verification. Section4.3.1, printed139, puts Con(Q)->Con(S2) in S1_2. Theorem1.2.7.1, printed87, supplies bounded-theory term bounds. The level1 sequent witnessing lemma in section3.2.2, printed128, supplies an FP witness selector without requiring a unique witness. These are the primary inputs used below.

Full S2 admits every bounded-formula induction instance. Recognizing bounded syntax and matching the induction pattern is polynomial. It does not require deciding the formula's truth or a quantifier hierarchy oracle. Testing all earlier premise pairs still costs polynomial time when proof references are implicit.

## Calibration argument accepted

The earlier note's B-only argument is valid. Apply Parikh to the bounded conditional matrix after adding a dummy branch. A fixed term bound yields a polynomial bound on binary witness length, not on its numerical value.

For the flat-history consequence, first compose ordinary B refutability -> ordinary Q refutability -> a literal halting history. Bound this single existential. A history explicitly recording all time steps gives t <= C(|D|+1), so t is polynomial in the supplied B-refutation bit length. No intermediate Q witness printer is needed.

The short-reverse exclusion is also valid under its stated external Cons(B) and ordinary Goedel-II assumptions. A hypothetical reverse giving a B refutation of polylogarithmic length in t, combined with the preceding bound, shortens a least-length B refutation beyond a fixed threshold. B can choose a least numerical refutation below a supplied witness using bounded minimization. Least numerical implies least bit length. The fixed eventual inequality poly(log n)<n is provable in B. The finitely many remaining standard codes can be ruled out in B using external consistency. This would prove Con(B).

The exclusion applies to the particular short reverse bound. A polynomial-in-t replay is not excluded. Nor does a short root address make a full dictionary and proof certificate short. The argument imposes no general formula-rank restriction and gives no impossibility theorem for every blank machine.

The note's finite T is the finite collection of B axioms used by its fixed proof bank. It is not a finite axiomatization of B. Its statement about polynomial finite-consistency proofs is correctly scoped to finitely axiomatized sequential theories; it does not assert that the particular T satisfies sequentiality. The cited source is [Pudlak, Reflection principles, propositional proof systems, and theories](https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf), arXiv2007.14835v1, section4.3, Theorem4.8, printed23.

## Stronger witnessed reverse accepted

The new argument uses the stronger metatheory S1_2 of the source consistency comparison. Write R_S and R_Q for Buss's own ordinary proof predicates. Classical contraposition and a dummy branch give

    S1_2 |- forall r exists q
      [(not R_S(r) and q=0) or R_Q(q)].

Use Delta-b-1 representatives and Parikh to bound q by one fixed term. The resulting bounded existential is Sigma-b-1. The level1 sequent witnessing lemma gives an FP selector f with S1_2-provable correctness on valid R_S inputs. Projection extracts the q component. Uniqueness of a refutation is unnecessary.

The extraction uses one fixed standard proof of the cited consistency comparison, followed by fixed logical and bounded-witness transformations. The witnessing construction is effective on that fixed proof. Any proof normalization takes place on this fixed metatheorem, not on each input refutation. This argument uses no consistency assumption, semantic oracle, nonuniform advice depending on the input, or search through all Q proofs. It is a conventional existence theorem for a single finite program. The cited fixed proof has not been expanded into an executable in this campaign.

Let K be the accepted native-to-ordinary-B decoder, h its B-to-source-S2 presentation conversion, and g the source-Q-to-campaign-G conversion. Their correctness is established in B, and their algorithms are polynomial. Since B contains S1_2, it proves correctness of

    J(X)=g(f(h(K(X)))).

There is no need to upgrade correctness of h or g to S1_2. The witnessing step happens before those transports, in the source predicates. Applying S1_2 witnessing directly to an arbitrary B-only theorem would be invalid, and is not the argument here.

This acceptance inherits the explicit ordinary-presentation dependencies in the pinned direct reverse paper, including cuts, earlier-row reuse, equality, quantifier side conditions, and the full S2 presentation conversion. It does not certify an unmaterialized numerical proof bank by execution.

## Width choice checked against the packet source

I independently reread packed-native-proof-delta0.txt sections1 and3 in the historical source. The positive stored width is in the second base-2^w digit, so 2^w <= X. The final row has a positive tag or positive AX head, so its initial place 2^(w(4+12(n-1))) <= X. Thus both w and n are at most |X| for every valid packet.

Scanning w=4 through |X|, extracting the header, and rejecting n>|X| before entering row loops is polynomial on invalid inputs too. The fixed-depth new constructor equations remain polynomial-bit computations. Nonunique decoding widths are harmless because the first valid decoding is sufficient. This pays the choice previously phrased existentially in the reverse decoder. No numerical search up to X is needed.

## Current status

Accepted as a conventional paper strengthening:

    B |- P_flatFour(X,1) -> Ref_G(Q,J(X))

for a fixed polynomial-time J in its conservative function extension.

The selector program, complete numerical proof bank and full executable translator remain unmaterialized. No practical polynomial exponent or machine-state count is obtained. A supplied-proof translator does not find a refutation from its length alone, does not establish a unary search bound, and does not recertify the original218-state table.
