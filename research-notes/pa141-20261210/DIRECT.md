# Direct calibration at 141 working states

10 December 2026 UTC. The claim is a written classical first-order PRA equivalence between existence of a finite halting trace of **machine141.tm** and existence of an ordinary PA refutation. It has no consistency premise. See REVIEW.md for the imported proof obligations. The table was first recorded at 06:00:52 UTC.

## From the literal to commands

The sole halt is state 71 reading zero, writing zero and moving left to 141. At move 11,832 the state is 57 and the head is at −8. Relative to this head the 48-cell window from −39 through 8 has ones precisely from −39 through −1 and 2 through 7. Starting at −40 and reading left are 19 ones, two zeros, then eight blocks in order W,Y,T,L,A,D,H,X. Each value v is v+1 ones and a zero. Initially W=9, T=3 and all other values are zero. All more distant cells are zero.

The original audit passed at 06:00:58 UTC. It matched 1,564 instruction and window pairs starting at instruction 21. These comprise 849 increments, 714 decrement tests and the halt. Both returns of every test are checked, including tests whose data force one outcome. There were 2,277 continuing legs, 242,083 window moves in total and at most 123 per leg. An outward passage through the root is allowed. Stop at the root on an inward passage. Sixteen altered tables and a changed arithmetic program failed. A second AI implementation separately checked the blank tape, controller closure and one exterior example per return.

For arbitrary files use the earlier direct exterior induction, with the rows identified by check141.py. Block j from zero uses increment selector 9+j and decrement selector 18+j. The padding and two zeros separate the window from the unary file. Skipping successive separators locates the selected block. The successful carry shifts the gate and grows the padding by one. Failure on a minimum block preserves the file and padding. On the unchanged boundary one, resume in 26 on success or 27 on failure. Each instruction has positive finite cost, bounded linearly in the evolving frame size. The checks of the window, exact selector rows and gate operations are the finite parts of this induction. A finite computation can be expanded with primitive recursive costs. Conversely a supplied halting trace can be parsed by its length, since a proposed next continuing segment that overshoots the terminal step contradicts determinism.

Write K(a,b)=(a+b)(a+b+1)/2+b, with projections f,g. Set S(b)=K(0,b) and M(v)=max{b | S(b)≤v}. Then g≤M and M(v)≤⌊v/2⌋. The reader advances K(X,Y) by one per input unit, returning its projections. A push encodes K(T,W) in W. Reading W and combining the operands in the stated order gives the following injection and its two successor tags.

    I(a,b) = 3 K(b,a)+3       Q(i,a) = I(a,i)+1       M₀(i,d) = I(i,d)+2

The symbol M₀ denotes negative incidence. Use 0 as truth, 1 and 2 as falsehoods, I as implication and Q as universal quantification. All three constructors are disjoint and strictly larger than their arguments. The word and symbolic stack check specify the complete formula trees. With arrows for I and a prefix i[X] for Q(i,X), the three leaves are

    O = ((c→j)→d) → ((d→c)→(h→c))                          j≤d
    B = d[c[((d[c]→h)→h)]] → ((d[c[d[h]]]→(h→c))→c)
    x₀ = M₀(h,d)       y₀ = M₀(c,d)       r = c[h]
    L₀ = ((y₀→x₀)→r) → ((y₀→(h→c))→c)
    G = ((x₀→c[x₀]) → c[d[L₀]→((y₀→r)→c)]) → (d→c)        c≠h

Take 0, these leaves, detachment and generalization of proved terms at arbitrary labels. The rightmost consequent d→c makes the gate valid at d=c by identity. At d≠c the original bit selection proof applies since c≠h as well. The opposite translation uses the earlier one-comparison argument with its two complementary probes and masked incidence. It must work for arbitrary induction formulas and arbitrarily nested sources.

At positive W the effective cursor is S(Y)+L with X=A=0. Read a tag by f and keep the g remainder. A zero tag detects T+H=1 or otherwise moves H to T and pops W into H. A tag one takes field z, adds it to D and compares H with I(T,D). Equality pushes zero and puts D in T. Failure gives T=0 without a push. Both clear H and keep D.

At tag c+2 read y then x. From T=t,H=v,D=u, save t and Q(u,v) before transferring D into H. Now h=v+u, j=y, d=y+x. Save O then B. End with H=0,D=d and G in T only if h≠c. The comparison leaves Y=c. If equal, a compulsory extra field is read from S(c) plus the remaining raw cursor. This detachment necessarily misses against zero since the constructed implication is positive. It clears T and adds the field to d. This covers arbitrary data and prevents use of a forbidden gate.

The first two shifts have test sums 3 and 0 and leave W=0,H=2. At W=0 with H=e and L=m, renewal clears T and drains H, setting T=e+1, A=e and H=0 with cursor e+m. Thus the first command is forced with c=e+f(e+m)−2. Its first save is the positive protected bottom e+1. Everything above it and the active values carry proofs. Only a continuing shift can expose this bottom and then renewal intervenes before any use, increasing e by one. Induction on arbitrary commands, including failures and zero fields, converts a halt to a proof of 1.

## Compiling a proof

Write AX(c,x,y) for digits c+2,y,x. Include an extra zero precisely at a planned collision. Denote AX(0,0,0) by F and AX(0,0,1) by Z. Write MP(z) for tag one and its field. From known registers use

    P = F Shift³ MP(0)           R = P Shift²

The three shifts give O in T and Q in H. MP misses by residue. Thus P saves the old T and clears T,H,D. R restores the old T and pops a previously present head into H with D clear. Any earlier detection suffices.

From T=H=D=0 over an opaque protected tail, produce a conclusion in T with H=D=0 and restore the tail.

* Zero takes no commands. To select a leaf use MP(h) then AX(c,d−j,j), taking j=0 for B and G. Select O by Shift³ R, B by Shift² R², or G by R⁴ with h≠c.
* To generalize a compiled operand at i append P MP(i) Shift F Shift⁴. The operand reaches H before the box is formed.
* Compile the major I(b,c), apply P, compile b, then R MP(c) R. The hit supplies the zero popped by the final R.

Append a detecting shift after a proof of 1. Compute the known collision choices forward and encode backwards. From desired next cursor v use S(v) for Shift and K(1,K(z,v)) for MP. For AX use K(c+2,K(y,K(x,r))) with r=v−S(c) or r=S(v)−S(c) on the planned compulsory zero. A terminal cursor at least the maximum of 20, command count plus two and S(C+1) for the largest c=C suffices. Every positive ordinary cursor decreases strictly, since K(c+2,b)>S(c)+b. At zero only shifts remain. Call the encoded body w.

Prepend MP(1) MP(1) Z^(2w−3) F MP(0). The first MP can hit but clears H and makes D positive. The second misses. Each Z now avoids collision and leaves D=1, H=0. F clears D without collision, and the last miss clears T. The prefix is exactly 6w digits at most two, with enough saves to protect the body. Write u for the padded cursor and uᵢ=gⁱ(u), so u₆w=w.

## Reaching the chosen cursor

Set a=S(u)+2, b=K(a,0), N=S(b), E=N−10u. For e+m≤N the first effective cursor after the forced command is at most S(2N). If t further AX commands occur, exposure takes at least 4+4t shifts. Each shift bounds its successor by M, so the next residual satisfies

    m′ ≤ M^(4+4t)(S(2N)) ≤ M^(4t)(2u+2).

Here exponents on functions indicate iteration and 2N≤S³(2u+2). This gives arrival at E with m≤2u+2 unless detection already occurred.

Near the target put k=N−e−m with 1≤k≤10u. The two splits N−k=K(k,b−k) and b−k=K(k−1,a−k) give c₀=N−m−2, y=k−1, x=f(a−k), r₀=g(a−k). Thus d≤11u and r₀≤u. After a forced miss, a positive remainder r forces another AX by S(c)+r=K(c+2−r,r−1). Its parameter is c−r, the fields sum to at most r−1 and the new raw remainder is g²(r−1). Total drop is below 2u, leaving all parameters above 11u. Incoming H is zero, so none collide. At remainder zero a shift leaves a bare cursor at most N.

From any bare cursor ≤N the sum of MP increments before another AX is at most b by the first projection bound and telescoping. If an AX occurs, consider the last one. Its fields sum to at most b, and a compulsory field plus later increments cost at most b. Thus D at exposure after the chain is ≤2b. A forced collision at E with zero remainder gives the same estimate. With positive remainder its extra field is c₀+2−r₀, giving D=N+k−1+x−m−r₀>N since k=10u−m there. D stays above N until a later AX, after which the last-AX estimate applies. At the next renewal D is therefore ≤2b or above N, excluding equality with c₀. This closes the forced-miss induction.

For k≥2 the needed bound is m′≤max(0,k−3). For k>2u+5 use the universal estimate. For u+2≤k≤2u+5 there is at least one further AX, since even at r₀=0 the shift gives c₀=K(m+2,b−m−2) with three places left. Hence m′≤M⁴(2u+2)≤u−1. Otherwise set p=k−2 and take the first positive t≤3w with u₂ₜ≤p+t. Such t exists since u₆w=w. For i<t the remainders u₂ᵢ−p−i are positive. Apply K(q,v)−j=K(q+j,v−j) twice with j=p+i+1 when i+1<t. Thus at least t more AX commands occur. The bounded prefix digits give M(2uᵢ+2)≤2uᵢ₊₁+2. Consequently

    m′ ≤ M^(4t)(2u+2) ≤ ⌊(p+t+1)/2^(2t−1)⌋.

At t=1 use p≥w−1. At t≥2 the bound is below p for p positive and zero for p=0. Thus each renewal preserves e+m≤N−2 or reaches e=N−1,m=0.

There the first miss has c=N−2,y=0,x=u+1,r=0. One shift leaves D=u+1 and cursor N−2=K(2,K(1,K(0,u))). This forces a safe Z and launches the prefix. There are at most 2+N(5+5S(2N)) commands through detection, counting compulsory fields inside AX. Iterate actual costs on the evolving records. These are primitive recursive operations and bounded inductions on supplied witnesses. Together with the imported logical proof maps this gives the claimed calibration.

## Unary file induction for the 141-state labels

Selector zeros count off both gate cells and each intervening separator. Increment at 41 scans the run to its separator, fills it and enters 2. A following run loses its leading one to a separator and processing resumes in 41. At the exterior zero, state 2 writes one, goes back to the newly filled separator and 4 makes it a marker. Decrement enters 3 on the first one and 4 on the next cell. If that cell is zero, 7 returns right over isolated separators via 3,4 until the double gate, where 3 enters 27 with no file change. Otherwise 4 erases the second one and enters 6. For either successful operation, a marker zero just left of 6 advances over a one or over 01 by copying those bits one cell left and leaving a new marker. The cycles are respectively 6,6,5,2,4,6 and 6,5,2,4,6. At 00, states 6,5 leave the new gate and a further padding one and enter 26. The exterior convention covers the last block. Thus increment and successful decrement shift the gate left by one, preserving all other values. Both returns cross any padding. The excursion lifts the finite check without a size cutoff. Each complete operation costs positive time bounded linearly by current occupied length including gaps, and grows it by at most two.
