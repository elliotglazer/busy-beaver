# How much can a remainder-beta code shorten an actual blank-tape run?

The following bounds apply to the fixed machine and configuration numbering in BETA-WHOLE-CONFIGURATION-BOUNDARY.md, SHA256 9d652643ba4bdf3c9c2abbf39dfa70c5036ec68ca376dc9ef179e11a03eaca48. A time estimate in this note concerns a genuine first-halting trajectory. The open point is whether every such trajectory has a duration polynomial in the *bitlengths* of its beta parameters.

## What the duration characterization uses

Fix a binary blank-tape table M with Q controls, start control 0 and halt control Q−1. Its relative configuration is C=q+Q·P(L,R), with Cantor pairing P(L,R)=(L+R)(L+R+1)/2+R. L and R are the binary stacks immediately left of the head and starting at the read cell. Beta selects C_i=b mod (1+(i+1)c). The predicate BH(b,c,t) checks the start code, every actual transition, liveness before t and halt at t.

I agree with the reviewed equivalence. Over B=IΔ₀+Ω₁, provability of BH→∃H FlatHalt(H) for fixed M entails a fixed polynomial bound on t in |b|+|c|+1, by bounded prefix uniqueness and Parikh. A comparison with a full explicit H only reads the beta entries individually. The intermediate Parikh bound may contain |t|; for each fixed degree d, sufficiently large t exceeds every fixed multiple of |t|^d. B proves the absorption by the ordinary fixed-exponent binary-length inequality. Conversely the polynomial bound pays for a literal blank simulation and its rectangular history. The zipper's left-move update R'=4 floor(R/2)+2w+(L mod 2) and its right-move update L'=2L+w encode the write before the move. The missing absolute head coordinate is reconstructible from the resulting move stream. Neither comparison treats an arbitrary list of distinct residues as a machine run.

Write B₀=|b|+2 and h=|c|. Under BH, b,c>0, the accepted configuration codes never repeat, and t≤(b−1)/c. All inequalities below have standard constants for the fixed table.

## Bound from the space occupied by the tape

The span W of the head and the set bits is |L|+max(0,|R|−1). When W≤w, write a=|L|. The triple (q,a,L+2^a R) encodes the relative configuration injectively, with a≤w and last field <2^{w+1}. Thus it can be packed below N=Q(w+1)2^{w+1}. Writing the old head never expands the old interval. At the first move from span ≤w to span >w, the new head is one new endpoint, and there is a set bit at the opposite endpoint, at distance w+1. Consequently max(L,R)≥2^w and the new configuration number is at least Q·4^w/2.

Set w=h+|h+1|+8. Then Q·4^w/2 exceeds 1+(2N+1)c. Suppose t≥2N. If some of the first 2N configurations crosses the span bound, choose the least crossing. Its beta modulus is at most 1+(2N+1)c, contradicting the preceding lower bound. Otherwise the first 2N indices inject into [0,N) using the explicit packing, since relative configurations on a first-halting trajectory are distinct. The injective weak pigeonhole principle in B excludes this. The graph is arithmetic Δ₀ with parameters: remainder, quotient, Cantor diagonal and the powers for a,w have bounded graphs, and all these powers are bounded by a fixed multiple of (c+1)(h+2). No array of length N is needed. Paris, Wilkie and Woods prove the needed factor-two result for Δ₀-definable injections in exactly this theory. [Corollary 2, printed p.1237](https://www.cs.umd.edu/~gasarch/TOPICS/provephp.pdf#page=4).

It follows that B proves t<2N=O_Q((c+1)(h+1)^2). The bound is polynomial in the numerical c. For each fixed d it yields a polynomial-bitlength duration if c≤B₀^d. In particular this closes the possibility of a fixed-c counterexample for the specified physical codec.

## Bound from interpolation of the real initial configurations

For each fixed M there are standard constants A,C such that B proves

    BH(b,c,t) and h² ≥ A B₀ (1+|B₀|)  imply  t ≤ C r (1+|r|),
    where r = 3 + ceil(4 B₀ / max(h,1)).

This argument uses a prefix of length polynomial in B₀, even when t itself is not available as a bitlength. If t is shorter than the tested prefix, the conclusion already holds. On a longer run let A_j be the actual configuration after j−1 steps. We can compute A_1,...,A_k for k polynomial in B₀ by ordinary step simulation, with the actual relative configurations equal to the beta selections. Each |A_j|≤C_M(j+1), since the maximum visited tape distance after j steps is at most j. In particular A_1=0.

Put H=(r−1)! and use the integer polynomial

    F(X)= Σ_{j=1}^r A_j (−1)^{r−j} binom(r−1,j−1) j^{r−1}
                      · ∏_{l=1, l≠j}^r (1+lX).

This is the Lagrange interpolant multiplied by H, so F(−1/j)=H A_j for j≤r. If F is nonzero, its degree D is at most r−1. Its coefficient L1 norm has at most C_M r(1+|r|) bits. To see this, bound the last product's coefficient norm by (r+1)!, j^{r−1} by r^{r−1}, binomial coefficients by 2^r and |A_j| by C_M(r+1). The complete coefficient list takes at most O_M(r²(1+|r|)) bits. The same estimates bound H. Thus all lists are constructed within a fixed smash bound from b,c.

Write m_j=1+jc. For j≤r, m_j divides Hb−F(c): in the ring modulo m_j, j is invertible and c=−1/j, while b=A_j. Every common multiple of the first r moduli has absolute value at least r c^r unless it is zero. Indeed the partial-fraction identity for these arithmetic-progression moduli gives ∏m_j dividing J c^{r−1}(r−1)! whenever every m_j divides J. Cancel the power of c using gcd(c,∏m_j)=1. The bound follows from ∏m_j ≥ c^r r!. This is the funded finite product lemma of LITERAL-HISTORY-ENCODING-AUDIT.md, applied to the first r moduli.

With A sufficiently large in the displayed hypothesis, h exceeds any fixed required multiple of r(1+|r|), except for finitely many small inputs absorbed into constants. For BH one also has c<b, so r does not degenerate from an arbitrarily large h. Since r h ≥ 4B₀, log₂(c)≥h−1, and log₂ H=O(r(1+|r|)), we have Hb < r c^r/2 for large inputs. The coefficient norm bound gives |F(c)| ≤ ||F||₁ c^{r−1} < r c^r/2. Hence the common multiple Hb−F(c) is zero. If F is constant then F=0 from A_1=0, yielding b=0, which cannot halt.

For nonconstant F with leading coefficient u, choose K=O_M(r(1+|r|)) so that some k≤K fails to divide u. The elementary progression estimate with c=1 gives lcm(1,...,K) ≥ 2^{floor((K−1)/2)} by taking a consecutive block in the upper half and dividing its product by the block's (length−1)!. Taking K larger than twice the bitlength of u plus a fixed constant suffices. If F(−1/k)/H were integral then k would divide u: reduce k^D F(−1/k) modulo k. Thus k>r and the integer

    e = k^D (F(−1/k)−H A_k)

is nonzero whenever the actual run reaches this node. Its bitlength is O_M(r(1+|r|)) by the preceding norm bound, D≤r−1, k≤K and |A_k|=O_M(k+1). But m_k divides e, since Hb=F(c), b=A_k mod m_k, and kc=−1 mod m_k. For large enough A, m_k exceeds |e|. This contradiction proves the stated duration bound. The argument still works if k is nonstandard in a model: its entire simulated prefix, all factorials, and the integer polynomial evaluations are bounded in bits by a fixed polynomial in B₀. Absolute values of signed integers are explicitly bounded in these computations. Uniform numerical exponentiation is not assumed.

There is also a simpler fixed-degree corollary. For each fixed d and M, B proves a *standard constant* bound on t under b≤(c+1)^d. Use r=d+2 actual standard rows in the same interpolant. For large c the modulus product bound, of degree r, exceeds both Hb and F(c), of degree at most r−1. The leading-coefficient nondivisor k is then a fixed standard index. Use finite unrolling through k or the earlier halt to finish. Small c bounds b and t numerically by a standard constant.

## What remains for a machine counterexample

Combining the two bounds gives the unconditional bit estimate in B

    |t|² ≤ C_M B₀ (1+|B₀|).

If h² is below the interpolation threshold, use the tape-span bound and |t|=O_M(h+1). Above the threshold, interpolation bounds t itself by a fixed polynomial in B₀. This is subexponential growth of the numerical time in the numerator's bitlength. It still permits durations above every fixed polynomial in |b|+|c| within one model. In a model containing such a witness, c would exceed every standard power of B₀, while |c|² would be below A B₀(1+|B₀|). No fixed table and model realizing a beta first halt in this remaining region have been found. The new bounds restrict that search without changing the original literal-history Con(Q) target.

The accompanying beta_zipper_bound_checks.py tests exact local span changes, span packing, fixed-table prefixes, the integer interpolation and leading-coefficient arithmetic, and genuine CRT-coded first halts. Its finite fixtures test the formulas, not the missing model construction.
