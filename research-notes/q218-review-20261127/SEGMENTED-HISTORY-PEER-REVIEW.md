# Independent theorem review: segmented circuit halting

Date: 2026-11-27. Additive independent review of a new arithmetic halting predicate.

Reviewed paper: q218-interface-20261127/SEGMENTED-CIRCUIT-HALTING.md, SHA256 14797e077cbc1bc9be7d604642822e9ae496bca698d12f94ac0aae8039522f98.
Reviewed generic checker: segmented_circuit_history.py, SHA256 5796e640e25a6c73c1df5a73bb23acc484806eb53c92582c61b2c48bae400d39.

## Decision and theorem

The generic definition and paper proof pass this review. For a fixed deterministic binary enumerator E with the phase contracts below, B proves

    exists p Ref_Ggamma(p) <-> exists D SH_E(D).

The exact proof-checking algorithm is now implemented independently in ordinary_q_input_verifier.py. The effective finite binary compilation described in the paper is sufficient for a conventional paper existence proof. The executable-artifact work still must produce the actual binary table/compiler and bind its phase invariant. The generic SH checker is already concrete; its small tests are not a substitute for that enumerator implementation.

The contracts are:
1. A(k) is a polynomial-time recognizable and constructible canonical physical configuration; A(0) is exactly the blank start, and k has O(width(A(k))) bits.
2. From A(k), the fixed physical table either accepts exactly when Ref(k), or returns after rejection to literal A(k+1), with all scratch erased and the head at home.
3. The complete phase, including initialization, cleanup, increment and relocation, has positive length and takes at most one fixed polynomial in |k|+2.
4. A complete literal accepting history permits ordinary bounded traversal and extraction of its accepted candidate. Since every increment costs at least one physical step, that candidate is at most the history's duration.

No hypothesis that Q is inconsistent, no efficient refutation finder, and no efficient selector for a least refutation is used in these contracts.

## The generic predicate is operational

D supplies binary K,S and a radius W, a circuit for the positive local length of each block, and one circuit for each whole physical configuration. The latter explicitly outputs every tape cell in the radius, the control, and the head position. The source validates gate topology and pays for all output wires.

The checks include the blank start, one exact table transition per local successor, liveness before the final halt, and exact equality of the full configurations at joins. No reset or tape rewrite is performed by a join. Block cuts may be placed anywhere; the reverse proof does not trust them as phase boundaries.

The checker is not polynomial-time as a global certificate test. Its bounded universal index tests can range over exponentially many pairs. This distinction is essential. SH is a bounded arithmetic predicate in the stated conservative smash language, but need not be a polynomial-time predicate.

The independent check_segmented_independent.py accepted three small literal one/two-step diagrams and rejected ten malformed cases. One rejection joins two individually valid pieces by an unpaid head relocation. Other cases alter an untouched tape cell, stutter, leave the radius, forge the blank start, or introduce a cyclic circuit. WorkBudget remains a distinct resource result, never logical acceptance.

## Forward construction

Given Ref(p), bounded minimization supplies the least mu <= p with Ref(mu). It need not compute mu by a feasible deterministic search. Take K=mu+1 and polynomial S,W in |p|+2.

A single polynomial-time algorithm on binary j,u constructs A(j) and simulates just one physical phase. Unrolling that algorithm gives polynomial-size circuits for its phase length and requested row. The generator pays for its fixed-width input and full row output. It does not print one separate circuit per j.

For j<mu, minimality and the phase contract give the exact endpoint A(j+1); for j=mu they give the actual accepting endpoint. B proves these universally quantified local facts. No array containing all mu phases is constructed.

## Reverse construction and induction audit

For arbitrary valid D, use live positions (j,u) with j<K and u<ell_j, followed by the terminal endpoint. A successor crossing a block boundary is the next block's zero position; the endpoint equality makes it one actual physical step.

Code a position by j(S+1)+u. The domain is bounded by K(S+1)+S, a numerical term in D because K,S are explicitly decoded header values bounded by D. Membership, circuit evaluation and canonical-A recognition have bounded definitions with polynomial-bit evaluation records. Their witnesses can be bounded by fixed smash terms. Thus the predicate 'this position is an exact canonical phase start' is Delta0 in B#, including its existential decoded candidate and evaluation tables.

The initial blank supplies a qualifying position. Full bounded induction in B proves bounded maximization for that predicate. This is not an invocation of unbounded Sigma1 induction and does not assume a coded list of all qualifying positions.

At the greatest canonical position decode k. Since the entire tape row is printed, |k|=O(W+1)=poly(|D|). Construct only P(|k|+2) authentic phase steps. Its complete scratch/history code has polynomially many bits in |D|; fixed Omega1/smash iterates fund it. No exponentiation at the numerical K or S is needed.

Bounded induction over this paid replay compares it to successive diagram positions. A premature final endpoint would equate a live authentic configuration with halt. An excursion beyond the diagram's radius would violate a stated physical transition. If the authentic phase rejects, its positive-length endpoint is a strictly later canonical start, contradicting maximality. Hence its candidate is an ordinary refutation.

## Relation to literal histories and EFA

B proves FH_M -> SH_M for every fixed table, by constructing a one-block lookup circuit from the supplied explicit history. In the standard natural numbers both definitions describe exactly the same finite run.

EFA=I-Delta0+Exp proves the reverse uniformly for each fixed table. A diagram contains at most KS physical steps, with W<=|D|. K,S<=D, so a coarse fixed polynomial in numerical D bounds the number of bits needed for all circuit evaluations, all rows and a padded rectangular output. Total exponentiation supplies that code. Bounded induction constructs the sequence and proves the joins. This is precisely the capacity that is unavailable uniformly in B.

Under metatheoretic Cons(B), the proposed dense enumerator cannot have a B-proof SH_E -> FH_E. Otherwise Ref(p) -> exists H FH_E(H), and Parikh gives a fixed polynomial bound on duration in |p|. Extraction from H supplies an accepted candidate k<=duration. For a least internal refutation p, one gets p<=k<=poly(|p|), impossible for nonstandard p. The finite standard exceptions are individually rejected. Ordinary Con(Q)->Con(B) and second incompleteness supply a model with a refutation, or equivalently prove the unprovability. Completeness then gives a model of B with SH_E but no FH_E.

This separation is for this specified circuit predicate and enumerator. It does not settle arbitrary numerical-configuration beta histories.

## Separate Busy Beaver transfer

Define a BB upper bound using the implication 'if a fixed n-state machine ever halts, it has a literal halt within N steps.' Replacing its antecedent by SH gives a stronger formal sentence in B, because FH implies SH. A true fixed-value SH version for enough states to include E would imply not SH_E after B checks that E does not halt within that standard N; hence it implies ordinary Con(Q). The paper calibration therefore supports the corresponding SH-based independence argument.

There is no established reverse implication from the FH-based BB upper bound to the SH-based one over B. Standard-model agreement of the functions is not enough for that internal transfer. Thus the new theorem is a positive deterministic-blank result for an alternative arithmetization, not a proof of the earlier full-history BB independence claim. EFA can identify the two formulations by the expansion argument above.
