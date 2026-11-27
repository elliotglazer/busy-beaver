# Independent Cantor-list arithmetic model review

27 November2026. Additive source and conventional paper review. The accepted historical wire-model files remain unchanged. This note reviews a different all-natural model suitable for a new arithmetic proof bank. It does not supply ordinary-Q proof packets or a machine.

## Exact definitions reviewed

Sibling q218-baseline-20261127 files:

- cantor_cadj_model.py, SHA256 37db6ecb6b63ac93e1a82bb5a63257f2d0a88a1e12e920c158c5c4fa72988217.
- cantor_cadj_arithmetic_bank.py, SHA256 fde1b11156256735cd388c69c0e95acf0fe9920465d7c46aae0e191d2d0fcd97.
- cantor-cadj-arithmetic-bank.json, SHA256 62fc84dc163ee4ad7597c3ce2e7ee58d600f2f811789b02d89f5a93031b983ee.

The JSON contains eleven explicitly expanded bounded definitions in ordinary arithmetic. The54 reported term shapes belong to model definitions and witness terms only. They do not include an unprinted proof bank or a Q interpretation.

## Every natural number is a valid model element

For x<2, lookup is empty and color is x. For x>=2, remove its parity and outer offset, then invert Cantor pairing to obtain a head h and tail t. Write h=2k+b with b a bit. Equivalently Node is the literal equation

    x=(t+2k+b)(t+2k+b+1)+2t+2+c,

where c and b are bits. The inverse is unique. Both key k and tail t are less than x, and (t+1)^2<=x.

There is no malformed-code convention in this model. Both0 and1 are legitimate terminal nodes with different colors. This avoids, rather than silently changes, the historical wire parser's invalid-wire case.

The Cantor inverse can be proved total in I-Delta0 by bounded induction. For Pair(a,b,n), increase n by moving to (a-1,b+1) when a>0 and to (b+1,0) when a=0. Triangular intervals prove uniqueness. Executable binary search or integer square root is an implementation choice, not a new arithmetic axiom.

## Exact adjunction identity

Define lookup(x,u) by the first matching key while following tails, and

    rho(x,u)=color(x) xor color(u) xor lookup(x,u).

For bits b,c, cons(y,b,x,c) is the displayed Node polynomial with key y and tail x. It decodes literally to that head and tail. Set b=color(x) xor color(y) and c=1-color(x). The resulting z satisfies

    rho(z,u) iff (not rho(x,u) or u=y).

At u=y, the new first record forces truth. At every other u, lookup is inherited from x and the flipped color complements rho. This includes u=z: z>x,y, so neither the new head nor the decreasing old tail can name z.

Every key in x's tail chain is below its owner and therefore below x. Hence lookup(x,x)=0 and rho(x,x) is false. These arguments use first-match lookup; replacing it by last-match lookup would change the proof.

## Literal power-position traces

Pow2(n) means n>0 and every odd divisor of n is1. It is a bounded formula. Its required laws have bounded-induction proofs: any such n>1 is even; halving preserves the property; doubling, product closure and divisibility of comparable powers then follow. No general factorization algorithm is assumed. The unique least power b strictly above v exists by bounded induction on v, retaining b until the next integer reaches b and then doubling.

For that b put D=2b^2 and r=b-1+2bv. The low bits of r are a unary width, a zero delimiter, and the binary payload v. Zero uses an empty payload and one delimiter. The first zero proves Record uniqueness: two distinct candidate power positions would make the smaller position both zero and one in the same quotient.

A trace uses W for concatenated records and a top marker, M for record-boundary bits, and U for the top marker's power value. Prepending v gives

    W'=r+D W,  M'=1+D M,  U'=D U.

The invariants U<=W<2U and M<U are preserved. The source requires Digit(M,a,D,1), so a record block has exactly its leading boundary bit and no interior boundary. A nonterminal record requires the next boundary at aD and the correctly decoded tail there. A terminal record requires aD=U.

Starting at boundary1, these conditions cover the whole packet through U. A disconnected extra boundary would have to lie inside a covered block, which the digit condition forbids. The executable verifier scans power positions, not every natural number below U.

## Polynomial numerical bound

Use H(x)=2(x+1)^8. Base traces are explicit: W(0)=2, W(1)=13 and W(2)=83. For x>=3, the tail t satisfies (t+1)^2<=x, while its new record factor satisfies D<=8x^2. Therefore

    W' < D(1+2(t+1)^8)
       <=8x^2(1+2x^4)
       <=2(x+1)^8.

These are fixed polynomial inequalities. Strong bounded induction constructs W,M,U within H(x). The arithmetic definitions use power values and bounded division; they introduce no total exponentiation symbol or unbounded sequence witness.

## Uniqueness and the suffix-bound issue

A supplied root-x trace is initially bounded by H(x). Its stripped suffix is not automatically known to meet H(t). Applying a smaller-root Trace induction before paying this bound would be circular.

The repaired proof uses an auxiliary LooseTrace(K,j,W,M,U), with all packet and value caps fixed at K. Root j and W,M,U are at most K. Its local equations are the existing record and boundary equations. Prove uniqueness of two such traces by bounded strong induction on U1+U2, retaining K.

The first record's width/factor is unique. For a terminal root, U=D, M=1 and W=r+D. For a nonterminal root, divide each packet and mask by its common factor D. The two suffixes have the same tail root, keep the ambient K bounds, and have smaller top-marker sum because D>=2. Their Record witnesses remain bounded: each remainder is at most the divided W, and b<=remainder+1.

This establishes uniqueness without assuming a smaller H(t) bound. Separately constructed H(j)-bounded traces then identify all valid supplied traces with the canonical one. Ordinary Trace(x) implies LooseTrace(H(x),x,...). This repair was independently checked before accepting lookup independence.

## Match, Lookup and expansion hygiene

Match requires a genuine marked power position below U, a nonterminal owner, and a Node whose key is exactly the queried u. Node itself bounds its key by that owner. Lookup either selects the least matching position or returns0 when none exists. A head lies at position1 and all tail positions are multiplied by D, so first-match behavior commutes with prepend. Trace uniqueness makes the resulting bit independent of the chosen certificate.

The independent expansion checker rebuilt all eleven macros using a separate fresh-name allocator and compared their results modulo alpha-renaming. It checked boundedness and free-parameter containment. The generator passes already expanded actual arguments into each macro and uses globally fresh binder names, so parameter capture is excluded for this emitted bank.

Finite literal graph tests evaluate each top-level bounded formula with independent arithmetic meanings for its called definitions. This is an explicitly limited test method; it is not exhaustive evaluation of every fully expanded quantified formula.

## Independent execution and status

The standalone JavaScript checker passed4096 diagonal cases,2304 exact constructor cases,156800 adjunction equations,4128 literal trace/marker/size cases and1023 bounded odd-divisor power tests. Large cases use256-bit inputs and include u=z.

The Python checker passed2637 small graph cases across Digit, Bit1, Pow2, NextPower, Color, Node, Record, Trace, Match, Lookup and Rho, and all11 hygienic macro expansions. The saved receipts state their precise scopes.

The model equations, bounded definitions and the above conventional I-Delta0 proof route are accepted as a mathematical component. The actual arithmetic proof packets, fixed interpreted-Q obligations and complete executable reverse compiler are still separate work. No semantic model is being substituted for an ordinary coded refutation theorem, and no literal-history or state-count obligation has been discharged by these checks.
