# Q: a different honest computation encoding may avoid the current guard

This is a focused informal design assessment, not a proved theorem for Q218 and not a new machine allocation.

Follow-up: FULL-B-TRACE-BOUNDS.md now supplies explicit circuit coding, a B proof of bounded evaluation and prefix uniqueness, and a conditional regular-enumerator theorem with both witness bounds. It also proves that generic conversion of succinct prefixes to dense histories would imply total exponentiation. The required precisely scheduled literal machine, its connection to the exact ordinary proof presentation, and any B comparison with the old HFS predicate remain open.

## What is fixed, and what was overconstrained

The reviewed targets/manifest.json freezes the three BB196 declarations and their meaning inputs. targets/champions-manifest.json freezes the K214, EFA303 and PRA243 declarations. Neither manifest freezes a future Q optimization target to Q218's square-pair HFS trace formula. The old Q218 result and its coding must remain unchanged as a reference, but it is too restrictive to infer that every new Q machine must use that trace representation.

The user's actual requirement is an internal equivalence with ordinary Con(Q). A new honest arithmetic definition of literal computation can therefore be proposed, provided its meaning is exposed and verified. Below EFA, internal equivalence of competing computation encodings is a substantive theorem. A circuit-tableau result would not automatically be a theorem about the old HFS formula or any existing frozen BB statement.

## The current obstruction is protocol-specific

Q218's reviewed weak-base trace construction uses iterated-exponential guards for its actual enumeration history, unary register fields, binary tape stacks and nested square-pair vectors. The J35 cut supplies those guards. The absence of unrestricted exponentiation in B prevents deleting them from that proof.

This proves neither that every deterministic proof-search machine needs such guards nor that every honest encoding of its run does. In particular, a long but highly regular computation may have a short description giving random access to each literal configuration.

The newly identified B-provable equivalence Con(Q) <-> Con(B) is useful, but does not itself provide a full-universe Q-refutation-to-computation transformation. One can keep ordinary Q as the source theory in the proposal below, or use B if its verifier is chosen with equal care.

## Candidate encoding: circuits for the actual tableau

For a fixed literal deterministic binary machine M, a certificate consists of a time bound N, a finite tape interval, and a Boolean circuit C. On inputs (t,i), C gives the actual tape symbol at cell i and time t. Additional outputs give control state and head position, or equivalent locally checked head/state markers. Evaluation is a standard bounded circuit-evaluation relation, with explicit bounds supplied by the circuit code and its gate count.

The arithmetic certificate formula asserts:

1. C is a well-formed circuit with sufficient input/output widths.
2. At t=0 its row is the blank tape and M's stated start control/head.
3. For every t<N and every relevant cell i, the two adjacent rows obey M's literal transition table. Symbols away from the head are unchanged. The head stays inside the represented interval; outside cells are zero.
4. No earlier row has halted, and the row at N has the actual halt control.

These are facts about the entire physical microstep computation. The definition does not mention Q proofs, a proof verifier's acceptance predicate, or an unproved macro-execution relation. In standard arithmetic any finite literal run has such a circuit, possibly a huge lookup circuit. Conversely the constraints describe an actual finite run by induction on t.

Inside B one must prove local-transition adequacy, circuit evaluation totality under the supplied size bounds, and the relevant uniqueness/induction lemmas. A conversion from every such circuit to a single flat HFS history is NOT assumed. That conversion may require precisely the large numbers avoided here.

## How a deliberately regular enumerator could have small circuits

Choose a deterministic machine that enumerates all binary proof strings by length and lexicographic order. Its ordinary-Q verifier runs in a fixed polynomial of proof-string length. Keep the ordinary quantified proof representation, including cuts and row sharing. Do not convert it to cut-free or ground arithmetic proofs.

Engineer each candidate block to start from a known configuration determined by that candidate, validate it, clear its scratch area, and advance. Pad the block to a uniformly calculable length L(ell), polynomial in the candidate length ell. The machine checks for halt at the designated end of the block. A fixed polynomial overhead for a one-tape, two-symbol implementation is allowed at this conceptual stage.

Given a clock t, recover its proof length, candidate number, and offset within the block. The cumulative block counts are sums of 2^j L(j) for j up to ell. Their binary lengths are O(ell+log L(ell)), and these sums can be calculated in polynomial time in ell. Random access to a configuration then requires simulating only the current candidate's polynomial-length block, not all earlier blocks. A circuit for that random-access algorithm can have size polynomial in ell even though the total number of candidates is exponential in ell.

From an ordinary Q refutation code p, use bounded minimization to choose the least valid refutation p0 <= p. The ordinary syntactic verifier must have its bounded definition and correctness proved in B. Every earlier candidate fails, so the regular block description gives the genuine computation up to the accepting block of p0. The circuit constructor hardwires p0 and a clock bound; it does not run the entire search. Its output bit length should be polynomial in |p|, within the resources supplied by fixed iterations of Omega1/smash.

The supporting general result is Buss's theorem that polynomial-time functions have provably total bounded definitions in S1_2, used through the established translation into B. See Handbook of Proof Theory, Chapter II, Theorem 1.3.4.1, printed p.104:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
This general result does not prove correctness of a particular proposed enumerator or circuit compiler; those are separate obligations.

The reverse direction must be equally concrete. From an arbitrary valid circuit tableau ending in halt, derive a candidate number and an ordinary Q refutation. Design the schedule so the candidate number is recoverable from the clock, rather than requiring the existence of a number encoding an arbitrarily long final tape. Prove the block invariant and exact verifier correctness in B. Thus the intended acceptance condition is obtained from literal behavior, not inserted into the definition of halting.

## Exact outstanding lemma

Construct a fixed two-symbol machine M, explicit bounded formula CT_M(C,N), and polynomially bounded circuit constructor F such that B proves both

    QRef(p) -> exists C,N CT_M(C,N)
    CT_M(C,N) -> exists p QRef(p).

The first proof must include least-refutation selection, exact block scheduling, all transition rows, circuit size/encoding bounds and the uniform circuit construction. The second must extract the actual accepted ordinary proof using the literal-machine invariant. No supplied iterated-exponential guard, restriction to a cut, semantic soundness of Q, or ordinary-Q consistency premise is allowed.

Then B proves (exists C,N CT_M(C,N)) <-> not Con(Q), with a halting predicate whose standard meaning is actual blank-tape halting. This is a plausible constructive route to the requested internal equivalence. It is NOT yet an established lemma, does not apply automatically to Q218's irregular persistent scheduler, and has no measured state count.

If the requirement is instead equivalence to the old HFS halting formula inside B, an additional CT-to-HFS conversion theorem remains mandatory. The proposal does not establish it and should not be presented as doing so.

## Optimization consequence

This proposal could remove the weak-base witness-size obstruction by changing the search schedule and arithmetic certificate together. It may cost states: regular padding, reset blocks, an ordinary proof verifier and circuit-friendly timing may be less compact than Q218's current program. Therefore it is a feasibility route to test before making any new 180-state forecast. It is not evidence for a smaller machine today.
