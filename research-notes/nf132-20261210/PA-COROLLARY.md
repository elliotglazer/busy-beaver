# A 132-state numerical bound for PA via pure New Foundations

Reviewer draft · 10 December 2026 UTC. This is an application of the 132-state NF construction to a question about PA. It depends on the external pure NF model input described below. It gives no PRA equivalence to PA refutability.

## Machine evidence

Use **machine.tm**. Its 264 arms include exactly one halt, 44 reading zero, writing zero and moving left into 132. After 431,118 moves from blank the control is 127, the head is at −10 and the tape has 579 ones. From −49 through −10 appear the complemented 40 bits of 598, most significant first. From −9 through 3 the bits are 1000101011001. From −50 going left there are 443 ones, two zeros and seven successive blocks of v+1 ones followed by a zero. The register order O,T,R,B,C,L,S has values 0,0,9,0,30,0,49. Elsewhere the tape is blank. This is instruction 2011 in the arithmetic program. W is still physically absent.

The supplied checker builds the six words and the arithmetic graph. The source replay covered 1,517 nonterminal sites and 2,232 phases, comprising the initialization and scans from the 1,517 success and 714 failure returns. Each site has a unique issued window. Carry the union of possible positive registers at each site, following both outcomes where possible. Use the incoming postcondition **before** joining masks when a scan tests an extra register known to be zero. The 24 such tests comprise 16 of O, six of L and two of C. Each takes the actual failure return. The longest phase has 333 window moves. The source tests included 768 ordinary files, 600 positive installation examples, a zero rejection control and 792 single-arm mutations, none surviving.

A separate PA-side implementation, replayed by 09:47:35 UTC, assembled the register graph in continuation order and retained complete zero or positive tuples. It checked 101,500 site and tuple pairs in 101,671 phases, with 2,277 exterior samples and 221,419 sample moves. These are counts for a different abstraction. Only the first checker is packaged here.

Both use the earlier NF file induction on the unchanged selectors, the two-zero gate and the return scans, including the exceptional installation. Successful ordinary operations increase padding by one and failed decrements preserve it. At the first W decrement the positive S block supplies one unit to install W=0, returning success with unchanged padding. This implements a virtual W=1 with stack S−1. No earlier test accesses an absent W. The finite identities, unbounded induction and positive durations have separate roles in the simulation.

## Changed comparison and initial stack

Write P(a,b)=(a+b)(a+b+1)/2+b. At comparison let t be the former top, h the cache C and v the charged B. The temporary combination restores the stack and leaves n=2P(v,t) in T. If h≤n, h successful C,T pairs leave C empty. Each of j successful B decrements adds two to T, giving B=v−j and T=n−h+2j. Once B is empty the T test discards these remaining units, with intervening failures of C and B. Exit with all three zero.

If h>n, the first T failure leaves C=h−n−1. Move B to T. The next C failure preserves T=v exactly when h=n+1. Otherwise retry at rank zero with C=h−n−2 and B=0. The cache strictly decreases, and a retry cannot return a nonzero result. These cases prove the comparison for all inputs, including zero, and justify reuse of the previous command equations despite changed durations.

The initial header value is 931, followed by ten blocks of the six formulas. The automatic comparison has B=0 and misses on the last formula. Subtracting one at installation increases the 59 earlier packed entries by one each and changes tail 49 to 48, which unpacks as 6 and 2. This uses P(a,b)−1=P(a+1,b−1) when b>0. The initial observation is zero. Sixty pops observe the increased entries and 6. When 2 is exposed the stack is empty, so reset precedes observation. The regular enumeration begins at epoch 2.

Import the earlier NF command proof for the following steps. Safe odd headers may be unproved, whereas every even value observed at a regular boundary must be generated. The observer accepts exactly 2. A coded derivation of 2 gives a command word over arbitrary incoming registers, with the implication compiled first in a detachment. If k is its serialization ending in 3, epoch P(k+3,P(0,k)) supplies the required cursor and stack protection. Positive cursors descend and zero-cursor pops exhaust the ordinary entries. Induction over earlier epochs and concatenation of positive-duration traces justify the compiler for internal proof codes, allowing earlier detection. These are written obligations in PA.

## The six rows and the finite theory

Write I(x,y)=2P(y,x) and E(x,y)=I(x,y)+1. Formula I means R(x,y), while E is implication. In term positions use left-associated application f x=I(f,x). Set A=1, Hx=E(0,x), Kx=0(Hx), T(x,y)=Hx y. In the first formula put x=c, y=b, u=a, w=E(x,y) and d=T(x w,y w).

    R(d(u y), T(x,y)(u x))
    R(a,b) → R(a c,b c)
    R(Kc a,c)
    R(b,c) → R(T(c,b) a,a)
    R(A b a c,b(Hc)(a c))
    R(a,b) → R(a,c) → R(b,c)

Use c>0, a,b≥0 and additionally a>0 for the last row. The seed is 0=I(0,0). The only inference is detachment. Let F denote generation of 2 and M blank halting of this table.

The fixed universal theory V has a relation ≡, application, unary K, binary h and constants S,Q, without built-in equality. Put U(p,q)=Q(Kp)q, e=U(Q,Q), w=h(q,p) and d=U(p w,q w). Universally close the following laws.

* The relation is an equivalence and application respects it in both arguments.
* Kx y ≡ x and S c b x ≡ c(Kx)(b x).
* U(p,p)z ≡ z and d(v p) ≡ U(p,q)(v q).
* Either p≡q or U(p,q)z ≡ U(p,q)r.
* ¬(e≡Ke).

There is no congruence axiom for h. The previous NF proof supplies the extensional application structure in a pure model, including the diagonal tester, the interpretation of 0 and 1 by distinct elements and externally chosen separating witnesses. This validates the six guarded rows, seed and detachment and falsifies 2. It also gives a model of V. Thus F is false and V consistent. By the machine argument M is false.

## What must be internal and why the diagonal works

Import the written PA proof of Ref(V) → F with finite two-sided sequent refutations. Under absence of F, the numerical relation gives a proper congruence on positive terms. For a finite list of required splits, extend by the next tester congruence when proper. Otherwise that tester is already constant. Earlier splits persist. A single formula quantifies argument lists for the nested tests, so induction does not require a decision procedure for properness. Cut elimination by rank and height and finite ground extraction would give an inconsistent list from any refutation. Enforce its splits and collect its atomic truth bits by induction on the finite list, obtaining a contradiction. The previous proof supplies the terms and extraction argument. The command proof above must also give PA a proof of F → M. An external equivalence alone would be insufficient.

Use the fixed interpretation τ of PA in V. Quotient application and K by ≡ and discard h. The tester and abstraction constructions give two truth values, sets as Boolean-valued elements, extensionality on sets, stratified comprehension and Frege Infinity. Interpret arithmetic on the least inductive set of finite cardinals. Successor adjoins one fresh element to a representative. Deletion and uniqueness of representatives up to cardinality yield injectivity. Use the least closed graphs for addition and multiplication and their totality and uniqueness proofs. With graph parameters and all arithmetic variables at the same type, relativized induction follows by comprehension. These fixed definitions, quotient proofs and arithmetic graphs are required. An unrelated model-existence result would not suffice. Each actual PA proof therefore translates by ordinary completeness and proof composition.

Let Pr(y) express existence of a V proof of sentence y and j code translation. Diagonalize in PA to obtain G equivalent to ¬Pr(j(⌜G⌝)). Write g for the actual code of τ(G). PA checks the computation and the fixed V proof of τ(G) → τ(¬Pr(g)). PA also proves that Pr(g) yields a V proof of τ(Pr(g)). Use formalized Σ₁ completeness for Robinson arithmetic and translate the resulting internal proof by hardwiring the finitely many translated axioms and quotient, domain and graph obligations. Term flattening, substitution, freshening and logical steps require syntax induction on arbitrary coded lists. This step requires no uniform translation of nonstandard PA induction instances.

Cutting gives PA a proof of Pr(g) → Ref(V). A PA proof of ¬M would therefore give PA proofs of ¬Ref(V), ¬Pr(g) and G. Translating the last actual proof gives a V proof of τ(G), hence Pr(g) and an actual V refutation by the same constructions. This contradicts consistency of V. Apply the numeral and padding argument below.

## Additional premise and scope

**External model input.** Use Holmes and Wilshaw, *New Foundations is consistent*, 18 June 2025 text, SHA-256 7657deaecd1aac8a3c5374d8535216371c83a95c18cbb4b2ae09dbc8dab04b2c. The import is the pure construction in sections 3–4 through pages 54–55, including union for full comprehension, together with Theorem 2.1 and the type collapse. Use the branches without urelements. The indicated cardinal choices are ω, ω₁ and the beth number at ω₁ in ZFC. Equiconsistency by itself would leave a missing step. This theorem has not been independently reproved or kernel-checked here. Without it, supply Con(pure NF) separately and use completeness.

With the indicated model input in classical ZFC and syntactic consistency of PA, this is a proposed numerical bound from 132 states. Without the model input assume consistency of pure NF as an additional premise. For any larger fixed state count redirect the terminal and add unreachable rows. For any fixed numeral bound PA can verify the continuing prefix and determinism, so a proof of that bound would yield a proof of divergence. The construction does not calibrate halting to PA refutability in PRA. The direct 141-state result is separate.
