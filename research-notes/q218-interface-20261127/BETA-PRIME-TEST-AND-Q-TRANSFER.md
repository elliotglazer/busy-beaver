# A prime-divisibility test on a literal run, and transfer back to ordinary consistency

Use the exact Cantor-zipper beta predicate BH and ordinary explicit rectangle FH of BETA-ZIPPER-DURATION-BOUNDS.md. The following tests whether modular information in an actual trajectory can force the spacing c to be large enough for the interpolation bound. It also identifies a sufficient use of beta in the original Q goal that does not require materializing every beta witness.

## A test on the actual four-working-state table

The complete table is below, with each field giving write bit, move direction and next control. Start A, blank zero, terminal H.

| Control | Read 0 | Read 1 |
|---|---|---|
| A | 1,R,B | 1,L,B |
| B | 1,L,A | 0,L,C |
| C | 1,R,H | 1,L,D |
| D | 1,R,D | 0,R,A |

The run reaches its first halt after 107 steps and leaves 13 set cells on the physical tape. For the zipper numbering, controls A,B,C,D,H have indices 0,...,4. Write A_k for the actual code at time k−1. A prime p with p not dividing c selects a nonzero class of indices k mod p by kc=−1 mod p. For *every* k in that class the modulus 1+kc is divisible by p. Hence every corresponding A_k equals b mod p. If each nonzero index class contains two tested configurations with different residues mod p, this prime necessarily divides c.

Applying that test to the 108 real configurations forces every prime through 53 to divide c. The common divisor is D=53#=32589158477190044730. At c=kD, every common factor of two distinct moduli 1+ic and 1+jc divides |i−j|≤107. It is coprime to D and hence is either one or a single prime from 59 through 107. Thus the prime constraints in this range are the entire pairwise non-coprime CRT compatibility test. Once the spacing exceeds every prescribed small remainder threshold A_i/i, generalized CRT represents the run precisely when these tests pass.

The smallest feasible multiple is k=520. No smaller positive spacing represents this actual run. At its minimum spacing c=16946362408138823259600 (74 bits), the canonical least nonnegative numerator b has 8553 bits. The combined modulus has 8554 bits. The artifact beta_107_minimum_spacing.py reproduces the table on a sparse physical tape, tests the modular restrictions, constructs b by generalized CRT and reselects all 108 actual codes. A separate integer calculation produced the same entire numerator. The statement about the least numerator is conditional on the least spacing.

There is an easier unconditional cost check for this table at any spacing. Its first two configuration codes are 0 and 6. Hence b=v(1+c) for some v≥0 and v=12 mod (1+2c). If v=12 then the terminal tail bound t≤(b−1)/c is less than 107 because c≥D. Otherwise v≥13+2c. So b>2c², and every beta witness for the 107-step run has more than 107 numerator bits. This standard halting experiment cannot establish the requested model separation.

## A sufficient structural upgrade

Suppose a fixed table has a B proof of the following prefix property: on an accepted BH(b,c,t) whose duration exceeds a fixed polynomial K(|b|+2), a funded prefix through K contains an explicit list of distinct primes and the two differing configurations in each required nonzero residue class for each listed prime. Suppose the product of the list has bitlength s satisfying s²≥A_M (|b|+2)(1+||b|+2|), for the constant A_M of the interpolation theorem. The test then forces that whole product to divide c. All these modular arguments and products have polynomially bounded binary witnesses when the prime list and annotations are funded by this prefix. Interpolation bounds t by a polynomial in |b|+2. Shorter accepted runs already satisfy the required estimate. The displayed structural condition therefore gives full beta-to-literal recoding for that table in B. The fixed 107-step experiment shows how genuine moves can force prime divisors. No such uniform prefix-property proof for an independent nonhalting table or an ordinary-Q detector is known from this test.

## A sufficient transfer for the original Q goal

Let Ref_Q(p) be the ordinary unrestricted first-order proof verifier, retaining shared lines. Suppose B proves both BH(b,c,t)→∃r Ref_Q(r) and the more selective forward theorem

    Ref_Q(p) → ∃b,c,t [ BH(b,c,t) and
       (c≤P(|p|+2) or |c|²≥A_M (|b|+2)(1+||b|+2|)) ],

for one fixed ordinary polynomial P. Parikh applies to this joint bounded witness condition. The chosen |b|, |c| and |t| are then bounded by a fixed polynomial in |p|+2. In the first branch the geometric numerical bound t≤O_Q((c+1)(|c|+1)^2) pays for the literal run from p. In the second branch interpolation pays directly from |b|. Either branch yields an actual FH. For the converse, every furnished FH can be represented by BH using CRT: compute its actual zipper codes, choose a positive spacing multiple of (t+1)! larger than every code, and combine the t+1 pairwise coprime moduli. All these operations have polynomial bit cost in the explicit FH. The assumed reverse implication now supplies an ordinary refutation.

This would calibrate the very same literal transition table to ordinary Con(Q) in B. It only constrains a choice of beta witness for each refutation, which could be easier to obtain than a theorem about every beta witness. No table with those two internal proofs has been found. The unconditional subexponential duration bound alone does not pay for its rectangular history.
