# Independent review of the whole-configuration beta bounds

Date: 2026-11-27. Additive review. No old history predicate or frozen snapshot is replaced.

## Reviewed result

Accepted at the paper level for the precise zipper numbering in BETA-WHOLE-CONFIGURATION-BOUNDARY.md. The new bounds constrain a genuine first-halting deterministic blank run, not an arbitrary sequence of distinct residues. They do not establish the still-missing general polynomial-bit duration bound.

Reviewed source: q218-interface-20261127/BETA-ZIPPER-DURATION-BOUNDS.md, SHA256 1bddd2e099bb57904c16f7d28460e8e164edd3e2362893545958fbfc487843ea.

The underlying boundary source has SHA256 9d652643ba4bdf3c9c2abbf39dfa70c5036ec68ca376dc9ef179e11a03eaca48.

## Fixed predicate

There are Q >= 2 controls, start 0 and halt Q-1. Write

    C(q,L,R) = q + Q ((L+R)(L+R+1)/2 + R).
    C_i = b mod (1+(i+1)c).

The bits of L start immediately to the left of the head; those of R start at the read cell. The machine writes before moving. The right update is (q',2L+w,floor(R/2)); the left update is (q',floor(L/2),4 floor(R/2)+2w+(L mod 2)). BH checks the zero start, these exact transitions, nonhalting before t, and halting at t.

The relative coding forgets an absolute translation only. Determinism and blank-tape translation invariance still imply that no relative configuration repeats before the first halt. A literal comparison reconstructs head displacement from the move sequence.

## Space-span argument

The span is W=|L|+max(0,|R|-1). For W <= w, the map

    (q,L,R) -> ((q(w+1)+|L|) 2^(w+1)) + L + 2^|L| R

is injective below N=Q(w+1)2^(w+1). The first increase beyond w places the new head at one endpoint and a set bit at the other, at distance w+1. Consequently C >= Q 4^w/2.

For h=|c| and w=h+|h+1|+8, this exceeds 1+(2N+1)c. Thus a first-halting prefix of at least 2N steps either crosses the span bound and violates its beta modulus, or gives a definable injection of 2N positions into N possible configurations.

The last step needs weak pigeonhole, not merely a claim that arbitrary long arrays are available. The packing graph is arithmetic Delta0: each beta value is retrieved separately and the bounded Cantor inverse and binary powers are local arithmetic graphs. No length-N array is constructed. Paris-Wilkie-Woods Corollary 2, printed p.1237, supplies the factor-two injective weak pigeonhole instance in I-Delta0+Omega1. [Primary source](https://www.cs.umd.edu/~gasarch/TOPICS/provephp.pdf#page=4).

This gives the B-provable numerical bound

    t < 2N = O_Q((c+1)(|c|+1)^2).

It becomes polynomial in input bitlength when c is bounded by a fixed power of |b|+2. It is not such a bound for arbitrary c.

Independent execution checks 65536 moves, 764 first-span crossings, 8192 packing/inverse instances, and 448 instances of the exact displayed modulus threshold.

## Interpolation argument

For a tested prefix of r steps the actual configurations A_j have O_M(j+1) bits; this also follows directly from the stack updates. The polynomial

    F(X) = sum_j A_j (-1)^(r-j) binom(r-1,j-1) j^(r-1)
                 product_(l != j) (1+lX)

satisfies F(-1/j)=(r-1)! A_j. Its coefficient norm has O_M(r log(r+2)) bits and its coefficient list polynomially many bits. These are funded prefix calculations, not a construction of the entire possibly long beta run.

Writing H=(r-1)!, each 1+jc divides Hb-F(c). The progression common-multiple identity implies product_j(1+jc) divides H(Hb-F(c)). Since the product is at least r! c^r, a nonzero common multiple has magnitude at least r c^r. Under the source's large-|c| hypothesis this exceeds both summands, forcing Hb=F(c).

The final contradiction uses the nonzero leading coefficient u of F. If F(-1/k)/H were integral, reduction of k^degree(F) F(-1/k) modulo k forces k to divide u. The elementary lcm lower bound therefore supplies a nondividing k=O_M(r log(r+2)). Such a k is necessarily greater than r, since the first r values were integers by construction. The nonzero residual

    k^degree(F) (F(-1/k)-H A_k)

then has O_M(r log(r+2)) bits but is divisible by the larger 1+kc. All coefficient calculations, this k search, and the actual prefix through k are funded polynomially in the supplied input bitlength. The argument also handles a constant F: A_1=0 forces F=0 and then b=0, impossible for BH.

The independent integer checks cover 1540 interpolation-node identities, 4180 leading-coefficient congruences and 880 progression divisibilities. The asymptotic inequalities and internal resource bounds remain paper arguments.

## Exact remaining gap

Put B0=|b|+2 and h=|c|. The large-h argument yields constants depending only on M such that

    BH and h^2 >= A B0(1+|B0|) -> t <= C r(1+|r|),
    r=3+ceil(4B0/max(h,1)).

For each fixed d, the same argument with fixed r=d+2 gives a standard constant bound under b <= (c+1)^d. Combining the large-h and numerical-c bounds gives

    |t|^2 <= C_M B0(1+|B0|).

This is a useful subexponential estimate. It still allows time exceeding every fixed polynomial in |b|+|c|. No fixed machine and model realizing the remaining possibility has been produced.

For this exact codec, the prior duration characterization says that B-provable beta-to-literal first-halting conversion is equivalent to a polynomial-bit duration bound. Thus the new paper narrows the unresolved conversion problem; it does not solve it.

A proposed Q construction using BH would still need both an internal ordinary-Q calibration and conversion to the required full literal histories. An appeal to standard-model equivalence or to the Chinese remainder theorem supplies neither internal capacity theorem automatically. Conversely, a verified conversion followed by a verified beta calibration would be a genuine solution. Neither has been obtained here for an unrestricted candidate.
