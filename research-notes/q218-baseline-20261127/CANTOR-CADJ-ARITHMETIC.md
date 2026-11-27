# Additive single-Cantor CADJ model: bounded arithmetic proof

Status: explicit model graphs and a conventional IDelta0 proof argument. The graph AST is executable and independently reviewed. Ordinary arithmetic proof packets, the final Q interpretation bank, and a blank-search machine are not emitted. This is an additive alternative to the frozen wire model K; none of K's pinned files changes.

## Exact source artifacts

- cantor_cadj_model.py, SHA256 37db6ecb6b63ac93e1a82bb5a63257f2d0a88a1e12e920c158c5c4fa72988217.
- cantor_cadj_arithmetic_bank.py, SHA256 fde1b11156256735cd388c69c0e95acf0fe9920465d7c46aae0e191d2d0fcd97.
- cantor-cadj-arithmetic-bank.json, SHA256 62fc84dc163ee4ad7597c3ce2e7ee58d600f2f811789b02d89f5a93031b983ee.
- cantor-cadj-model-checks.json and cantor-cadj-arithmetic-bank-checks.json are finite-check receipts, not arithmetic derivations.

The eleven expanded graph definitions use only equality, order, 0, 1, 2, addition, multiplication and bounded quantifiers. Constants 1 and 2 mean S0 and SS0. Order is the usual definitional extension of arithmetic. The JSON fixes all binders and bounds; names used below abbreviate those literal formulas.

## 1. Objects and the literal witness

Put P(a,b)=((a+b)(a+b+1))/2+b. This notation is only explanatory: the formal pairing graph is 2n=(a+b)(a+b+1)+2b.

Every natural x is an object. Its color c(x) is its parity. Codes 0 and 1 have empty lookup. For x>=2, Node(x,c,k,b,t) is the literal polynomial equation

    x=(2k+b+t)(2k+b+t+1)+2t+2+c,   b,c in {0,1}.

It has exactly one tuple. Moreover k<x, t<x and (t+1)^2<=x. Define

    cons(y,b,x,c)=(x+2y+b)(x+2y+b+1)+2x+2+c.

Thus cons has precisely head key y, head bit b, tail x, color c. It is an ordinary fixed arithmetic term.

Lookup L(x,u) follows the decreasing tail and uses the first key equal to u, defaulting to 0. Define

    rho(x,u) = c(x) XOR c(u) XOR L(x,u).

The proposed adjunction witness is

    z=cons(y, c(x) XOR c(y), x, 1-c(x)).

There are four literal +/* witness terms, one for each color pair, in the JSON. No variable exponentiation, sequence function or recursively evaluated numeral is hidden in that term.

## 2. Elementary arithmetic needed

Work in IDelta0 with its usual arithmetic presentation. The following arguments use fixed bounded induction instances; they do not appeal to arbitrary polynomial-time function totality.

Euclidean division by positive d is proved by induction on a, retaining quotient q and remainder r<d for a=dq+r. At a+1 either increment r or reset it to 0 and increment q. The witnesses are <=a+1. The ordered semiring laws prove uniqueness.

For Cantor unpairing use bounded induction on n. From pair(a,b,n), if a>0 take (a-1,b+1) at n+1; if a=0 take (b+1,0). Both are ring identities and the new coordinates are <=n+1. For uniqueness put s=a+b. The permitted interval is

    s(s+1) <= 2n <= s(s+3) < (s+1)(s+2).

Distinct diagonal sums have disjoint intervals; within one diagonal, cancel 2 to recover b and then a. Parity and this unpairing prove Node existence and uniqueness. Its inequalities follow directly from the polynomial equation. In particular s>=t gives x>=t(t+1)+2t+2>=(t+1)^2.

The elementary ordered semiring, cancellation and discreteness facts used here have their usual fixed bounded-induction proofs. They must be included in an eventual literal arithmetic packet bank; they are not being assumed to be theorems of bare Q.

## 3. Powers as numbers, without an exponentiation graph

Pow2(b) is b>0 and: each odd divisor d<=b of b equals 1. Divisibility and oddness are the bounded formulas in the JSON.

An odd divisor d of 2m divides m: write d=2h+1 and 2m=dq; parity forces q even, and cancel 2. Therefore Pow2(m) implies Pow2(2m). Conversely Pow2(2m) implies Pow2(m), because every divisor of m divides 2m. A power other than 1 is even: an odd b would itself be a forbidden odd divisor.

Strong bounded induction proves:
- if Pow2(a), Pow2(b) and a<=b, then a divides b;
- if both are powers, their product is a power.

For the first assertion halve both positive nonunit arguments and apply the induction hypothesis at the smaller b. For the second halve a, with b a fixed parameter, then use the doubling fact. These are bounded induction formulas: universally bound the secondary arguments by a parameter C, and bound divisibility witnesses by the larger argument. Consequently different comparable powers differ by a factor at least 2.

NextPower(v,b) asserts Pow2(b), v<b, and either v=0,b=1 or 0<v,b<=2v. Existence follows by ordinary bounded induction on v, keeping the current b while v+1<b and doubling it when v+1=b. Uniqueness follows from the factor-at-least-2 gap. Thus the witness b is <=2v+1.

## 4. Digits and one record

Digit(w,a,d,r) means a,d>0, r<d and w=a(dq+r)+s for q,s<=w, s<a. Bit1(w,a) uses w=a(2q+1)+s. These are ordinary Euclidean digit graphs; all extraction, uniqueness and rescaling identities follow from division uniqueness.

Let b be NextPower(v), d=2b^2 and r=b-1+2bv. The actual formula writes r+1=b+2bv. Then 0<=r<d. The block has low 1s at every power below b, a 0 at b, and the value payload above it.

Record(w,a,v,d) requires this block to equal Digit(w,a,d,r). The bounds b<=w+1 and r<=w are adequate for every present record: r is a digit of floor(w/a), hence r<=w; if v>0 then b<=r+1, and if v=0 then b=1.

Record decoding is unique. For two proposed powers b1<b2, b2 is divisible by 2b1. The first proposed record has bit 0 at b1 of floor(w/a), while the second has bit 1 there. This is impossible. With b fixed, division recovers v and d. This proof works at any positive a, not only at power positions.

## 5. Trace format and the missing suffix-bound issue

The exact Trace(x,W,M,U) graph has bound H(x)=2(x+1)^8. U is a power with U<=W<2U. M<U is a mask of record starts, including position 1. At every marked power a<U:
- Record(W,a,v,d) holds, v<=x, and a*d<=U;
- Digit(M,a,d,1) says this whole record block has precisely its initial boundary bit;
- if v<2, its next position is U;
- otherwise Node(v,c,k,b,t), a*d<U, a*d is marked, and its next record has value t.

The root record has value x. In particular disconnected extra boundaries cannot be accepted: the root starts a chain, each nonterminal record forces the next start, each record excludes interior starts, and a terminal record ends at U.

For the formal uniqueness proof, do NOT assume a stripped suffix already satisfies H(t). Introduce an auxiliary bounded formula LooseTrace(K,j,W,M,U), using exactly the same structural clauses, but replace all packet, owner-value and record-factor bounds by the fixed ambient parameter K. Require j,W,M,U<=K. The real Trace(x,...) implies LooseTrace(H(x),x,...).

At a nonterminal root, unique record decoding gives r,d and unique Node gives t. Divide W and M by d and U by d:

    W=r+d*W',  M=1+d*M',  U=d*U'.

The suffix satisfies LooseTrace(K,t,W',M',U'). Every marked suffix position a corresponds to d*a in the original. The mask equation and digit rescaling preserve all local clauses. A suffix Record witness still satisfies its own b<=W'+1 bound, because its payload r'<=W' and b<=r'+1. No H(t) estimate is used.

Now use bounded strong induction on U1+U2, with K fixed, to show uniqueness of two LooseTraces of the same root. For a terminal root, the clauses force U=d, M=1 and W=r+d. For a nonterminal root, both unique root records and Nodes agree and both suffix markers decrease, so apply the induction hypothesis to their two suffixes. Reconstruct W,M,U. A precise bounded induction matrix is the universally K-bounded assertion about all pairs whose marker sum is <=s; thus no unbounded induction or sequence collection is involved.

## 6. Existence with a polynomial numerical witness

For a terminal value use W=r+d, M=1, U=d. The exact traces for x=0,1,2 are respectively

    (W,M,U)=(2,1,2), (13,1,8), (83,33,64).

Given the canonical trace of the unique tail t, prepend the record for x:

    W'=r+d*W, M'=1+d*M, U'=d*U.

Power closure and the digit identities prove all Trace clauses. Values in the suffix are <=t<x. Also U'<=W'<2U' and M'<U'.

For x>=3, NextPower(x)<=2x gives d<=8x^2. The tail inequality yields

    W' < 8x^2(1+2(t+1)^8)
       <= 8x^2+16x^6
       <= 2x^8
       < 2(x+1)^8.

The penultimate inequality holds for x>=3; x=0,1,2 were handled literally. Since M',U'<=W', the entire certificate fits H(x).

The bounded strong-induction formula can be taken as

    forall j<=s exists W,M,U<=H(j) Trace(j,W,M,U).

Its step uses the smaller numerical tail and the displayed explicit witnesses. This supplies a genuine IDelta0 argument for total traces, rather than a bit-capacity assertion requiring Omega1.

## 7. Lookup, independence and the CADJ laws

For a supplied trace, Match(a,u,l) means the marked record at a is nonterminal and its unique Node has key u and bit l. The least matching a, if any, exists by one fixed bounded least-number argument for this Match formula. If no match exists, return 0. This is the exact Lookup formula.

Existence follows from total traces and bounded minimization. Functionality follows from trace uniqueness and least-position uniqueness. The ordinary prepend identity is therefore valid independently of the chosen certificate:

    L(cons(y,b,x,c),u) = b              if u=y,
                       L(x,u)         if u!=y.

It follows either by the canonical traces or by the same division/rescaling map on Match positions. The terminal lookup is 0.

Strong bounded induction on x proves u>=x implies L(x,u)=0 (u is a parameter): the head key is <x and the tail is <x. The induction formula is the bounded universal prefix of this assertion, with Lookup expanded. Hence L(x,x)=0 and rho(x,x) is false.

For z in section 1, at u=y the head bit cancels c(x) XOR c(y), so rho(z,y)=1. At u!=y the tail lookup is unchanged and the color is flipped, so rho(z,u)=NOT rho(x,u). Therefore

    forall x not rho(x,x),
    forall x,y exists z forall u
        [rho(z,u) iff (not rho(x,u) or u=y)].

The u=z case is included, not excluded by a freshness side condition. The construction gives z>x,y and the same identity proves it directly.

## 8. Finite-fragment and interpretation boundary

Let T_C be the ordinary first-order theory consisting of the seven Q axioms and the two universally closed arithmetic sentences in section 7, with rho expanded to its pinned bounded AST and order replaced by its ordinary definition. This is an exact finite arithmetic theory, not all IDelta0. The preceding argument proves its two added axioms in IDelta0 using finitely many bounded induction instances.

The current packet has not serialized those induction derivations into ordinary G proof rows. An explicit local interpretation into Q must bind the actual finite induction instances and the fixed Q+ interpretation bank. Nelson's chapter 6 supplies a fixed domain-refinement construction for Q+; the finite-fragment construction in Ferreira--Ferreira section 3 supplies the next cut step. Both are being bound separately. No unspecified per-input induction scheme may enter the compiled bank.

The 54 core term templates in the JSON include only the graph definitions and four witness terms. The eventual term stock must also include the fixed arithmetic derivations, domain/graph interpretation and logical suppliers. Once these are fixed, variable-only instantiation yields a fixed finite stock for all formula-field arithmetic terms. This controls terms of supplied proofs; it does not generate their arbitrary quantified bodies from unary input, and it gives no blank-search time bound or TM state count.
