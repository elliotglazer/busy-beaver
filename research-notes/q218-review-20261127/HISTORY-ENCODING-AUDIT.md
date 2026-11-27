# Independent audit of the machine-history encoding

27 November 2026. Additive review; earlier frozen files are unchanged. This review concerns B = I-Delta0+Omega1, ordinary Q proof strings, and the meaning of the machine halting formula. It does not assert an all-machine impossibility theorem.

## The actual convention used in this campaign

The paper definition is in consistency-calculus-20261119/q/FULL-B-TRACE-BOUNDS.md, section 3. A history with time N and tape-window radius W has row width

    w = (2W+1) + max(1,|2W+1|) + q
    L = (N+1)w.

Here q is a fixed state-field width. The N+1 rows are concatenated with a leading length marker, so 2^L <= H < 2^(L+1). Section 2 spells out the blank initial tape, centered head, exact local transition, nonhalting controls before N, and final halting control. Its circuit version reads these same fields through circuits; the dense version stores them directly. q183-20261127/FLAT-EXTRACTION.md explicitly adopts this rectangular format.

This is a conventional mathematical encoding schema, not a standalone emitted bit-offset verifier for every machine. The reviewed proofs use its stated field and length properties. The campaign has not shown that all other conventional weak-arithmetic history formulas are interchangeable with this schema in B.

The conservative presentation B# is documented in q218-review-20261127/B-PRESENTATION.md: length, halving and smash have total bounded graphs, full bounded induction is retained, and finite signature does not mean finitely axiomatized. A fixed smash term in an input D supplies any fixed polynomial in |D| bits. It does not supply a string of arbitrary numerical length D.

## Rectangular storage is unnecessary overhead

A blank one-tape machine visits only positions between -t and t in t transitions. An equivalent rectangle can use W=t; unused wider margins can be removed from a supplied history. That rectangle uses O(t^2+t log(t+2)) bits. A machine confined to a small window can use less, but the leading marker still supplies at least one bit per time step.

A standard event log is smaller. Record t and, for i=0,...,t-1, the control q_i, signed head position h_i, read bit r_i, write bit w_i, and move d_i; also record q_t and h_t. All controls, bits and moves have fixed width; signed positions lie between -t and t and use O(log(t+2)) bits. The marked serialization has O(t log(t+2)) bits and at least t bits. Zero-step and small t cases are handled separately.

The checker requires q_0=start, h_0=0, q_i nonhalting for i<t, q_t=halt, and the exact finite transition-table equations. To verify tape reads, it checks for each i: if no earlier j<i has h_j=h_i, r_i=0; otherwise r_i equals w_j for the greatest such j. The last-write condition uses bounded quantifiers over the supplied rows. No missing macrosteps or unspecified tape evolution are allowed.

B proves both translations. From a rectangle, extract the state/head/read/write fields and recenter the head; every output field is polynomially bounded in its supplied input length. From an event log, for each time i<=t and position h in [-t,t], set the tape bit to the write of the greatest j<i with h_j=h, or zero. Bounded minimization and induction establish the last-write invariant and the exact transition equations. The resulting rectangle has O(t^2) bits. Since t is at most the event-log bit length, a fixed smash term in the log supplies all output and auxiliary arrays. The converse translation has polynomial length too.

Thus B proves existential halting equivalence for the rectangle and this full marked event log. Charging t^2 bits is avoidable; charging at least order t serialized steps remains. The log need not be reconstructed by an exponentially long computation.

## What follows from Parikh, and the precise scope

For any fixed bounded history predicate FH(D), if B proves

    Ref_Q(p) -> exists D FH(D),

Parikh gives a fixed B# term bound on D, hence a polynomial bound on |D| in |p|. A polynomial halting-time bound follows if B also proves duration(D) <= P(|D|) for a fixed polynomial P. Both the rectangle and marked event log meet this condition. Replacing the quadratic rectangle by the event log changes degrees and constants, not this necessary polynomial-time conclusion.

A history predicate with only a short numerical time header does not meet that condition merely because it describes individual local steps. The length or materialization argument has to be proved. Parikh by itself bounds the certificate's bit length, not the numerical value of its time field.

For the same reason, an externally fixed standard t is different from a uniform theorem forall t exists history. Each actual standard finite run can be written out and checked with a finite B proof. The collection of those external finite checks is not a B proof that all numerically indexed histories exist.

## Beta coding requires a separate comparison

The usual beta function can be written beta(b,c,i)=b mod(1+(i+1)c). Without a length-capacity condition, beta(0,1,i)=0 describes an all-zero sequence of any supplied numerical length t with only O(log(t+2)) input bits. Materializing its marked bit string uniformly would give 2^t. Thus the phrase 'a beta-coded sequence of t entries' does not itself imply t <= poly(|code|), and there is no generic B-feasible materialization theorem from that premise alone.

This example concerns arbitrary sequences or nonhalting prefixes. It is NOT a counterexample for a first-halting TM history. A final distinct halting control, finite alphabet, exact local dynamics, and the chosen configuration representation can impose extra numerical constraints on beta parameters. Those constraints require proof. In particular, a beta sequence of fixed-alphabet step tags and a beta sequence of arbitrary-size numerical configurations are different cases. No blanket equivalence or inequivalence for all first-halting beta conventions is asserted here.

CRT construction in the other direction can encode a supplied full finite sequence with polynomially many bits in the full sequence's explicit size. That observation does not reverse the missing materialization direction. An added capacity witness supplying at least t bits makes the ordinary bounded recoding argument available, at the cost of restoring the length resource.

## Circuit/local-access histories

The same historical source, section 2, defines CT_M by bounded circuits for tape/state/head with all local equations checked at every bounded time and cell. It explicitly avoids collecting all rows. Its two-state shuttle example in section 3 shows that uniform conversion of those succinct prefixes to dense prefixes would imply total exponentiation. The source correctly labels this as a prefix result, not a proof that halting equivalence fails for any specific machine.

Hence circuit/local-access histories can have the intended standard finite-run meaning while their internal equivalence to marked full histories remains unproved in B. Adopting them changes the arithmetic halting predicate unless the comparison is established or the task expressly chooses that predicate. Local verification alone does not make the two representations internally synonymous.

## Corrected reporting rule

The established boundary is for bounded history predicates with a proved polynomial duration-versus-code-length bound, including ordinary full marked rectangles and the event logs above. It is not a theorem about every formula that represents TM halting in the standard natural numbers. No machine is accepted or rejected solely by switching to an unreviewed succinct encoding. The unresolved general beta first-halting comparison must not be described as solved.