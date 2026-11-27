# Unguarded remainder-beta histories of whole configurations

Date: 2026-11-27. Additive robustness audit. The target remains ordinary Con(Q) over B=IΔ0+Ω1 with full explicit binary blank-machine histories. No alternative halting predicate is substituted into that target.

## Result of this bounded audit

I have not established that every unguarded remainder-beta first-halting history can be materialized in B, and I have not found a counterexample consisting of an actual fixed blank deterministic machine. The open question is sharpened below to an exact polynomial-duration criterion for one concrete, ordinary configuration numbering.

The earlier frozen LITERAL-HISTORY-ENCODING-AUDIT.md (SHA256 3a2382eb336777b17da45330a00f9127f91fd5c25cb69d2698aad9700e273738) did not fix a numbering for its unresolved phrase 'arbitrary-size configuration numbers'. It proved the finite-alphabet and guarded cases. We must not read a theorem about this new concrete numbering back into that source.

## Concrete configuration numbering for the test

Fix a binary one-tape table M with Q controls numbered 0,...,Q−1. Start control is 0; halt control is Q−1. Q≥2. A tape configuration relative to its head has two natural-number stacks:

- R has the current read bit in its least significant position, followed by cells to the right.
- L has the immediately left cell in its least significant position, followed by cells further left.

Unwritten outer cells are zero. Leading zero digits are discarded. This represents a finite-support tape relative to its head; it does not store an absolute head coordinate. Translation invariance makes that sufficient for the next step and halting. The actual absolute head coordinate is reconstructed by summing the literal moves when producing a rectangular history.

Use Cantor's pairing P(a,b)=(a+b)(a+b+1)/2+b and encode

    C(q,L,R)=q+Q·P(L,R).

The remainder modulo Q gives q. Bounded binary search for the diagonal of the triangular pairing gives L,R; these functions have explicit polynomial-bit computations. Every number decodes canonically. The blank start has code 0.

For a table entry on (q,R mod 2) with new control q', written bit w and move direction:

    right: (q', 2L+w, floor(R/2));
    left:  (q', floor(L/2), 4 floor(R/2)+2w+(L mod 2)).

These formulas are the exact physical write and move. A transition is required only from a nonhalting control. Let Step_M(a,a') be this fixed bounded relation. Its one-step decoder/encoder is feasible in B.

Set a_i=beta(b,c,i)=b mod(1+(i+1)c). Define BH_M(b,c,t) to assert a_0=0, Step_M(a_i,a_(i+1)) and nonhalting control at every i<t, and halting control at t. All quantifiers are bounded in the supplied b,c,t. No divisibility or bit-capacity guard is included.

## Exact duration characterization

For this fixed M and codec, the following are equivalent at the level of existence of ordinary B proofs:

(A) B proves BH_M(b,c,t) implies existence of a full explicit first-halting history FH_M.

(B) There is a fixed standard polynomial P such that B proves

    BH_M(b,c,t) → t ≤ P(|b|+|c|+1).

The polynomial may depend on the fixed table and codec. This is not a uniform bound over every table.

Proof of (A)⇒(B). A supplied explicit rectangular history H can be converted to its sequence of relative-stack configurations within polynomially many bits in |H|. Its tape width, row count and all stack lengths are funded by H. Compare this sequence with the beta selector by bounded induction up to the lesser of the two alleged halting times. Both start at code 0 and Step_M is functional. If either time were smaller, one sequence would have a halting control where the other requires a live one. Thus the times coincide. This argument reads beta entries individually; it never materializes the long beta array.

Apply Parikh to the bounded-matrix theorem (A), using a dummy output when BH is false and packing the explicit history's auxiliary fields. It yields a fixed term bound and hence

    t ≤ |H| ≤ C (|b|+|c|+|t|+1)^d

for fixed standard C,d. Put L=|b|+|c|+1. The elementary eventual inequality between t and a fixed power of |t| absorbs the self-reference: after increasing constants, t≤C'(L^d+|t|^d). If t exceeds both 2C'L^d and a fixed standard threshold, it also exceeds 2C'|t|^d, a contradiction. B proves this fixed-exponent inequality. A polynomial in L absorbs the remaining finite threshold. This gives (B).

Proof of (B)⇒(A). A fixed smash term in the input b,c supplies storage for a polynomial in L steps and a full rectangle of radius t. Simulate the literal table from blank tape for at most t steps. The relative-stack code of that simulation agrees with beta at each step by bounded induction and the exact displayed transition formulas. BH therefore forces the first halt at t. All actual cells visited lie between −t and t. The resulting marked full rectangle has polynomially many bits in L. No unbounded-time simulation or exponentiation in the numerical t is assumed.

Consequently there is no separate fast materialization trick that would avoid the missing duration estimate. A proof of halting equivalence for this unguarded codec must, by this argument, entail such an estimate.

## Two necessary constraints that do follow

First, for c=0 every beta entry is zero, so BH is false for this nonhalting blank start. Also b=0 gives the constant-zero sequence.

For b,c>0 put k=floor((b−1)/c). For every i≥k, (i+1)c≥b, so 1+(i+1)c>b and a_i=b. Thus a purported first halt at any t>k would already have the identical halting configuration at k. B proves

    BH_M(b,c,t) → t ≤ floor((b−1)/c).

This bounds the numerical time, but can be exponential in the bitlength of the beta parameters. It does not supply (B).

Second, every configuration in an accepted first-halting beta trajectory is distinct. If a_i=a_j for i<j≤t, determinism propagates equality up to t−j further steps. If j<t, the earlier index t−(j−i) then has the same halting control as t; j=t is already contradictory. Bounded induction on the displayed beta values proves this without a packed array. This is an exact necessary condition, not a claim that arbitrary injective beta sequences are machine trajectories.

## Why generic residue examples are insufficient

For an odd prime p≥5, beta(p,1,i), i=0,...,p−2, has its first zero only at the final entry. Its code is short compared with that length. But it cannot be a deterministic first-halting trajectory with zero as the halt: its first value is 1 and its penultimate value, p mod(p−1), is also 1. Repeating the initial configuration before a first halt violates the preceding determinism lemma. This rejects a tempting sequence counterexample; it is not a machine counterexample.

Likewise the constant-zero prefix, a family of machines whose transition tables change with a parameter, or a machine receiving a variable nonblank input does not by itself refute (A) for one fixed blank-input M.

In fact, if a fixed M really halts at a standard time t_0, finite unrolling already supplies a B proof of its literal trace, and deterministic comparison proves that any BH witness has time t_0. An external asymptotic family of compressed runs is therefore not the needed separation. To refute (A) for a fixed nonhalting M, one sufficient approach would be a model of B containing a BH_M witness but no FH_M witness, with this exact codec. No such model is constructed here.

## Established cases remain separate

The earlier proof for beta-coded finite-alphabet transition IDs uses a fixed-degree product of b minus each possible label, followed by the arithmetic-progression common-multiple estimate. A whole-configuration selector is not a finite-alphabet selector. Projecting its control or read bit gives a bounded function, but no already supplied remainder-beta code of that projected sequence. Constructing that code by CRT without a duration bound would beg the materialization question.

The earlier positive header condition, c divisible by every integer through t, still forces t=O(|c|+1) and therefore funds reconstruction even for whole configurations. A supplied explicit t-bit capacity does the same. Neither condition is present in BH_M above.

Buss's Handbook §1.2.8(m)–(o), printed pp.92–94, uses explicit delimiter sequence coding. Its beta selector does not supply a theorem about this unguarded arithmetic-remainder representation. A targeted primary-source search during this pass did not locate a theorem resolving (A); that is a report of this search, not a claim of literature-wide openness.

## Executable checks and limit

beta_whole_configuration_checks.py checked 16,384 codec round trips and 4,096 moves against an independently represented sparse physical tape. It constructed and checked 123 CRT-coded first-halting runs of sampled fixed tables, rejected 123 corrupt initial codes, and rejected the 23 prime-sequence nonexamples described above. These checks validate the displayed codec and test fixtures. They do not establish the general polynomial-duration bound.

Status: (A) is unresolved here for arbitrary fixed M. The exact criterion (B), the numerical tail bound, and the deterministic distinctness lemma are the new paper-level results of this pass. The ordinary Con(Q) goal and its full-history predicate remain unchanged.