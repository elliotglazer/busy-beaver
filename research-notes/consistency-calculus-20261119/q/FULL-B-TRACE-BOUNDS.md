# Full-B computation bounds for the Q track

## Subsequent correction: the conditional dense-history bridge is refuted

The later root argument in ../review/q-dense-enumerator-obstruction.md,
independently checked by q_calculus, constructs a model of B with an ordinary
Q refutation but no exponential of any ordinary Q-refutation code. It uses
a smash-closed cut of a model of EFA plus ordinary Q inconsistency, available
by the Wilkie-Paris nonprovability theorem. Thus the necessary condition in
section5 below is not merely open: B cannot prove it.

The same argument covers numeric exhaustive enumeration of feasibly decoded
alternative proof codes when the dense history has at least one bit per
elapsed step and acceptance time is at least the candidate's numeric code.
This excludes that specified design family, not every deterministic Q
machine. The circuit-tableau sufficient-conditions theorem below is unchanged.
Earlier statements below saying the conditional impossibility is unproved
record the state before this follow-up and are superseded by this correction.

Paper analysis, 19 November 2026. No new machine, state count, or full-B acceptance is claimed. Here B means I-Delta0+Omega1, with its usual conservative extensions for binary length and smash. Ordinary Q proofs retain first-order quantifiers, arbitrary cuts, and references to earlier proof lines.

## Result

The circuit-tableau proposal avoids a particular resource requirement: collecting every time slice into one long binary integer. B can check a circuit's values and prove uniqueness of its literal computation without that collection. This is a genuine local-tableau encoding, with every individual TM move checked. It is not a B-verified conversion to the old Q218 HFS-history predicate.

Two unconditional coding lemmas and a conditional architecture theorem are proved below. The architecture theorem requires a new, precisely scheduled machine or an equally strong random-access theorem for an existing one. Neither condition has been established for Q218. A polynomial-time proof verifier alone does not supply it.

For dense histories, the exact remaining resource obligation is conditional on the least ordinary Q refutation. Lack of unrestricted exponentiation does not, by itself, prove that this conditional obligation is impossible.

## 1. Codes, lengths, and the available bounds

Write |x| for binary length, with |0|=0. A binary word b_0,...,b_(l-1) is encoded by

    word(b) = 2^l + sum_(i<l) b_i 2^i.

The initial one is a length marker. Given its code p, the word length is |p|-1. Numeric order on positive codes enumerates these words by length, then by their binary value. Invalid proof words are rejected.

Choose an ordinary finite-alphabet proof syntax with explicit formula strings and backward line references. Fix a verifier V for that syntax. The comparison to the campaign's exact ordinary proof predicate must be supplied if its presentation differs. No Herbrand, cut-free, semantic-valuation, or cut-restricted predicate is substituted here.

Let l=|p|. For every fixed polynomial P, B supplies a number with at least P(l) binary digits. One explicit bound is obtained by setting

    S_0(p)=(p+2)^a,
    S_(j+1)(p)=S_j(p)#S_j(p).

Choose fixed a and j with 2^j at least the degree of P, increasing a for its coefficients. Since |x#x|=|x|^2+1, B proves |S_j(p)|>P(l). Existing powers below S_j(p) supply all powers of two with exponent at most P(l). Thus words and tables with polynomially many bits in l can be constructed by bounded induction with a supplied common bound.

This does not supply a word with p bits. Its marker would be 2^p, whereas a fixed composition of these functions has only polynomially many bits in |p|.

In particular, if V runs for T(l) steps, T a fixed polynomial, its own ordinary dense verification trace has O(T(l)^2+lT(l)) bits and exists in B. The issue is the history of deterministic blank-start enumeration before V reaches a refutation.

## 2. A completely bounded circuit-tableau predicate

The following details close the evaluation-size issue left unspecified in ADDENDUM.md.

Use Boolean gates INPUT, ZERO, ONE, NOT, AND, OR. A circuit has h input bits, g gates, and r output wires. Number gates from 0 to g-1 in topological order. An operation gate's predecessors have smaller numbers. Each record has a three-bit tag and two d-bit fields, with d=max(1,|g|,|h|). Encode its g records in a word with the marker above and fixed record width 3+2d. Encode the r output indices similarly with width d. The circuit code c is a fixed nested Cantor pair of h,g,r,d and these two words. All components are at most c. Require h<=g and r<=g. Header, record, and backward-wire checks are bounded formulas.

For an input a with at most h bits, let Eval(c,a,v) say that v is a g-bit word of gate values and every gate equation holds. Each possible value-word is below 2^(g+1). The circuit's record word already has at least g data bits, so 2^(g+1)<=2c for a well-formed circuit. A bound 4(c+1) is sufficient without special cases. Prefix value-words can be constructed one bit at a time by Delta0 induction on j<=g, all witnesses bounded by 4(c+1). The recurrence either appends zero or one and preserves the bound; an induction on j gives uniqueness. Therefore

    B proves WF(c) -> forall a<2^h exists! v<4(c+1) Eval(c,a,v).

Here 2^h is extracted below the existing circuit code, not obtained by assuming unrestricted exponentiation. Gate and output bit extraction use division and the existing bounded powers. The evaluation relation and every output-bit graph are Delta0 in the conservative extension, with explicit bounds in the original language after eliminating its definitions.

For a fixed literal two-symbol machine M, use three circuits c_s,c_h,c_q. The first returns a tape bit S(t,i); the others return the numeric head position H(t) and control Q(t). A finite tape interval has indices 0,...,2W, with original tape position zero represented by W. Their time width is max(1,|N|), their cell width is max(1,|2W+1|). Concatenate these bounded input fields. Output fields have enough bits for 2W and M's finite state set. Forbid out-of-range heads and controls.

Define CT_M(c_s,c_h,c_q,N,W) by the preceding well-formedness conditions and the following bounded assertions:

* At time zero, every S(0,i)=0, H(0)=W, and Q(0) is the literal start state.
* For each t<N, Q(t) is not the halt state. Read the unique transition (q,s)->(q',s',D) in M's finite table, where q=Q(t) and s=S(t,H(t)). Require Q(t+1)=q', H(t+1)=H(t)+D, and 0<=H(t)+D<=2W.
* For every i<=2W, require S(t+1,i)=s' when i=H(t), and S(t+1,i)=S(t,i) otherwise.
* Require Q(N) to be the literal halt state.

For the left move at zero, use the equation H(t)=H(t+1)+1; no negative integers are needed. Cells outside the interval are permanently zero, and the head never visits them. There are no unverified macrosteps and no reference to Q syntax in CT_M.

All quantifiers are bounded, including the individual evaluation witnesses by 4(c+1). The formula quantifies over times t<=N; it does not encode a sequence of N evaluation witnesses.

### Coding lemma A: uniqueness without collecting rows

B proves that two valid circuit prefixes for M agree at every common time, with tape coordinates translated to the same interval. For fixed circuit codes and a common finite interval, use the bounded induction assertion

    heads and states agree at t, and forall i<=2W tape bits agree at t.

The initial assertion follows from blank startup. Agreement at the head selects the same literal transition, after which head, state, and every tape cell agree. This is Delta0 induction up to the common time bound. It does not construct any flat tape row or history integer.

The same argument compares a circuit prefix with a dense prefix supplied as a parameter. In standard arithmetic, CT_M therefore describes exactly a finite blank-start halting computation: circuit evaluation gives each finite row, and local determinism gives the run. Conversely, an actual finite run has a finite lookup circuit. The latter standard-model observation is not a B proof of uniform circuit/dense conversion.

## 3. Dense conversion really adds an exponentiation obligation

Fix a dense binary history format with row width

    w=(2W+1)+max(1,|2W+1|)+q,

where q is enough bits for a control state. Concatenate the N+1 rows and add a length marker. Its total data length is L=(N+1)w. Every code H for this format satisfies

    2^L <= H < 2^(L+1).

These expressions mean the bounded exponentiation graph with its witness; they are not total function symbols in B. Given such H, bounded arithmetic extracts its highest set bit, and then the power 2^N because N<=L. Consequently the existence of this dense history implies that 2^N exists, regardless of the simplicity of the tape contents.

### Coding lemma B: generic succinct-to-dense prefix conversion implies exp

Consider the fixed two-state blank-tape shuttle:

    a,0 -> 0,R,b;       b,0 -> 0,L,a.

Complete the unused 1-transitions arbitrarily, keeping the two working states. For each N, a circuit prefix with W=1 has tape constantly zero, state a/b determined by parity of t, and head 1+(t mod 2). Its circuit code has O(|N| log(|N|+2)) bits with the explicit gate-record convention above, including input padding. B constructs it by the bounded procedure in section 1 and proves every local transition.

If B proved that every such succinct prefix had a dense history in the preceding format, it would prove forall N exists y (y=2^N). It does not prove that totality. Thus a uniform prefix-conversion theorem cannot be used for free, even for this fixed machine and extremely simple circuits.

This is a prefix result. It does not prove that circuit-halting and dense-halting are inequivalent for any particular fixed blank-start machine. The shuttle never halts. In particular, it does not prove that the QRef-conditional conversion below is impossible. Those stronger conclusions do not follow from this example.

## 4. Exact bounds for a regular ordinary-proof enumerator

The following is a sufficient-conditions theorem, not an assertion that the present Q218 program satisfies the conditions.

Let candidate codes be 1,2,... as in section 1. Require a fixed literal two-symbol machine M whose nonhalting continuation M* has these properties, all verified in B:

1. After a fixed startup time d_0, candidate k occupies exactly L(|k|)=a(|k|+1)^d literal steps, with fixed a,d and L>=2. The accepting transition is the last transition of that block. Earlier transitions do not halt. If the candidate is rejected, the next block starts in a canonical configuration determined by k+1. M* takes the rejecting continuation even when V accepts.
2. There is a fixed random-access algorithm A(k,r,i) for M*'s literal tape, head, and state at offset r in candidate k's block. Its running time and used tape are bounded by a fixed polynomial in |k|+|r|+|i|. Its local transition equations, startup, reset, and block-boundary equations are proved in B. This may be obtained by simulating one polynomial-duration block from its canonical initial configuration. It cannot be obtained by merely postulating an abstract verifier step.
3. The only change from M* to M is the final literal branch of a block. That branch halts exactly when V(k) accepts. The final head movement and tape write are specified, so the halting row is also a polynomial-time function of k. B proves V(k)=1 iff k is an ordinary Q refutation.
4. All cells used through candidate k lie in an interval of radius at most S(|k|), S a fixed polynomial, and the random-access description includes the literal single-tape, two-symbol compilation. It does not stop at a register-machine or multi-tape description.

The exact start time of candidate k, with l=|k|, is

    Start(k)=d_0 + sum_(1<=j<l) 2^(j-1)L(j)
                   + (k-2^(l-1))L(l).

This is computable in polynomial time in l: there are l-1 summands, and each has O(l+log L(l)) bits. All powers used are below 2k. In B the partial sums are bounded by d_0+kL(l). The end time End(k)=Start(k)+L(l) obeys

    d_0+k <= End(k) <= d_0+kL(l).

Given t>=d_0, the current candidate and its offset are recovered by bounded binary search using Start. There are O(|t|) iterations on O(|t|)-bit integers. The candidate is at most t+1. For startup times, use the fixed literal startup table.

### Conditional bridge theorem, forward direction

Assume QRef(p). By bounded minimization select the least p_0<=p with QRef(p_0). This uses a bounded proof-check predicate and Delta0 minimization. It is not claimed that finding p_0 is polynomial time in |p|.

Let N=End(p_0). The grouped sum above constructs N in B, and

    N <= d_0+p_0 L(|p_0|) <= d_0+p L(|p|).

The random-access algorithm recovers the current candidate from t, then simulates only its current block, returning the literal cell/head/state. Build a circuit for this polynomial-time algorithm, hardwire p_0, and select the explicitly specified halting row when t=N. Since |N|=O(|p_0|+log L(|p_0|)), the resulting circuit code has at most P(|p_0|) bits for a fixed polynomial P. Its size and construction therefore fit the S_j bound of section 1. The uniform machine-to-circuit construction unrolls polynomially many local Boolean updates; its correctness is proved by bounded induction on this polynomial step count.

For times strictly before the last accepting transition, every completed candidate k<p_0 is rejected. Thus M*'s reset continuation is M's actual continuation. Inside the final block the two machines still agree until the specified accepting transition. The fixed final-row selector supplies that literal transition's output. Each required transition equation follows from conditions 1-3, so B proves CT_M for these circuits, N, and W=S(|p_0|).

The size bound is polynomial in |p_0|. It is not polynomial in the time N, and the certificate does not contain N rows. No truth or soundness principle for Q is used.

### Conditional bridge theorem, reverse direction

Given an arbitrary valid CT_M ending at N, suppose no candidate k<=N+1 is a Q refutation. Compute M*'s random-access circuits through N. Their codes have polynomially many bits in |N|, and B constructs them as above. Every scheduled candidate in that interval is at most N+1 and is rejected. Conditions 1-3 therefore make this an M-prefix with no halt through N.

Coding lemma A compares that prefix with the supplied CT_M. Their final controls must agree, contradicting the latter's halt control. Hence

    B proves CT_M(c_s,c_h,c_q,N,W) -> exists k<=N+1 QRef(k).

No extraction of an arbitrarily long final tape word is used. The only proof code extracted is a bounded candidate number. Combining the directions gives

    B proves [exists c_s,c_h,c_q,N,W CT_M] <-> [exists p QRef(p)]

under the four explicitly stated, B-verified literal-machine conditions. This proves the resource part of the regular-enumerator proposal. It does not discharge those conditions for a particular machine.

## 5. What remains for the dense predicate

For this same regular enumerator, an accepting dense history at time N necessarily supplies 2^N and hence 2^(p_0), where p_0 is its first accepted candidate. Therefore a full-B equivalence using this dense predicate would in particular imply

    exists p QRef(p)
      -> exists p_0 [LeastQRef(p_0) and exists y (y=2^(p_0))].

This is a necessary condition, not a sufficient one. A convenient sufficient guard is existence of 2^F(p), where

    F(p)=(d_0+pL(|p|)+1)
         * (2S(|p|)+1+max(1,|2S(|p|)+1|)+q).

Under that guard, bounded induction constructs the dense rows from the circuit description; each prefix history is bounded by twice the supplied power. The guard also supplies the smaller powers used by row and bit extraction. This yields the guarded forward implication. The reverse implication follows from the same verified schedule/verifier argument and does not need a new enormous witness.

One cannot remove this guard merely by replacing F(p) with a polynomial in |p|. End(p_0) is at least p_0, even though its binary length is small. Nor does B's failure to prove unconditional exp refute the displayed conditional consequence: its antecedent is ordinary Q inconsistency. A separate argument would be needed for any conditional impossibility claim.

For the old square-pair HFS encoding, the concrete obligations are larger still. The reviewed Q218 envelope starts with the numeric parameter c+v+256, builds V=2^((c+v+256)^3), H=2^(V^2), then bounds literal time by 65536H(5H+1230). It constructs tape stacks and nested Vec/nth witnesses under further exponential guards. Those are established guarded upper bounds for that protocol. They supply neither a lower bound for all protocols nor a polynomial-bit-length proof translation for ordinary Q proofs.

## 6. Consequence for the next machine design

The proposal does not fail because circuit evaluation needs 2^N. It does not. Its real uncompleted requirement is a random-access description of the actual blank-start enumeration, including every physical microstep, with a B-verified construction of polynomial bitlength. Merely replacing Q218's trace formula by CT_M does not provide that description.

Exact block timing matters. If block k takes an input-dependent polynomial time, obtaining the global clock can require summing the running times of all earlier candidates. A polynomial upper bound does not make that sum computable in polynomial time in |k|. An oblivious fixed schedule, exact padding plus reset, or a separately proved polynomial-time summation formula is required. The state cost of enforcing this in a literal two-symbol machine remains unpriced.

A concrete next construction is an ordinary-Q verifier evaluated by fixed sweeps over a bounded workspace. Keep the candidate as a binary word. Compile a fixed polynomial-time syntax checker to a Boolean circuit for each input length, evaluate every gate without early exit, record its acceptance bit, and clear the entire workspace before advancing. Implement each access by a complete sweep, selecting the requested address while still traversing the same window. Prove that both sweep count and sweep length depend only on input length, including the counter updates and circuit generation. Start by writing the finite source program and its literal step-count equations, before optimizing states. Ordinary formulas and proof lines must remain explicit; gate sharing is for verification, not cut elimination.

The block length need not literally be a monomial. The theorem and grouped-sum proof extend unchanged to any nondecreasing, polynomially bounded L(j) that is itself computable in polynomial time in j and has B-verified exact timing. For example, after proving data-independent timing, L(j) can be calculated by running one j-bit dummy block, which takes polynomial time in j. The grouped sum has only |k| terms. This avoids inventing a padding mechanism whose own cost has not been verified.

This construction would remove unary storage of large candidate values and provide a route to a short literal-tableau circuit. Binary candidates alone do not make a dense full search history small: there are still at least p_0 blocks before the first accepted numeric code p_0. Dense-history acceptance therefore continues to need the separate conditional resource theorem.

Even after that design, acceptance of the circuit predicate as the intended arithmetic halting predicate must remain explicit. Its standard meaning is literal finite halting, but its internal comparison with dense or frozen HFS halting is not established. If the intended goal requires the latter comparison, the conditional exponentiation obligation remains. No code transformation in this report changes ordinary Con(Q).

## Sources and status

Buss, *First-Order Proof Theory of Arithmetic*, section 1.3.1, describes the bounded exponentiation graph, Omega1, and the growth bounds of its terms. Sections 1.3.3-1.3.4 place S1_2 inside B and establish bounded definitions of polynomial-time functions and computations. These are the primary arithmetic resources used here. The coding and schedule arguments above are derived in this note, not quoted theorems about Q218.

https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf

Read-only campaign references: q/ADDENDUM.md; review/consistency-comparison.txt; review/consistency-comparison-subagent/followup-20261119.txt; the archived guarded-physical-hfs-envelope-v2.txt pinned in q/receipt.json.

Proved on paper: bounded circuit evaluation; uniqueness of circuit prefixes in B; generic dense-prefix conversion would imply exp; the regular-enumerator sufficient-conditions theorem with explicit bounds. Not proved: that Q218 satisfies those conditions, that a new <=190-state machine does, or that the circuit and old HFS halting predicates are B-equivalent. No Lean or machine execution was run.
