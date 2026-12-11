# A 159-state witness for ordinary ZF

## 1. Statement and reduction

Write T for the effective presentation of ZF specified in IMPORTS.md. Work in classical ZFC and assume Con(T). Define U(n,b) to assert that for every n-working-state binary table on a two-sided all-zero tape, if it ever halts then it halts within b moves. Count entry into the separate halt state. We argue that for each standard n ≥ 159 and b ≥ 0, T does not prove U(n,b).

The machine searches for a finite derivation of the number 1 in the calculus of §4. Two implications have different uses.

* **Inside T**, a coded T refutation yields such a derivation. The search and tape inductions then give a finite halting trace.
* **In the metatheory**, an actual halt yields such a derivation, and the converse logical comparison contradicts Con(T).

The precise imported lemmas are separated out in IMPORTS.md. The principal changes here are the eight-register control, a shorter stack operation and the proof that the new sequence of search attempts cannot skip all witnesses.

## 2. Reading the table

Number the 159 lines of machine.txt from 0. The fields apply on reading 0 and 1 respectively. A token gives the bit written, unit direction and next state. Complete the only missing action, `---` at state 101 reading 0, by writing 0 and moving right into halt. Start in state 0 at position 0 without any input.

A dispatch has state 88 at position −8, cell 39 of the window with cells 0 to 47 at positions −47 to 0. Cell 0 is the low bit. Reading leftwards from position −48 gives a pad of ones, two zeros, then W,Y,T,L,A,D,H,X in that order, each value v represented by v+1 ones and a zero. All further cells are zero. The register T denotes the stack top when used in a configuration.

Three whole-tape equalities from blank have the same window, hexadecimal 7e7fffffffff. Unlisted registers are zero.

| Defined moves | Pad | Nonzero registers |
|---:|---:|---|
| 11,960 | 19 | W = 9, T = 3 |
| 31,584 | 74 | W = 3 |
| 42,726 | 91 | H = 2 |

Start the proof invariant at the last equality, site 18. This bypasses any need to interpret the earlier contents as proofs.

### Arithmetic for arbitrary lengths

The selector on the one at cell 0 is 9+j for addition and 18+j for conditional subtraction, with j numbered from zero. It counts j+2 zeros going left, reaching state 43 or 3 on the selected rightmost one. In increasing position order the file up to the pad is A 0 1^m B 00, with m positive and A,B concatenations of blocks 0 1^k for positive k. B comprises j blocks.

Write [q] immediately before the cell being read. For S made of pieces 1 and 01, the rows checked in verify.py give

    0 [6] S 00   →   S 00 1 [26]
      [7] S 00   →   S 00   [27]

Indeed each first piece Z passes to the left of the marked position, changing 0 [6] Z into Z 0 [6], or [7] Z into Z [7]. The two final zeros give the exits. Induct on the pieces. For subtraction state 4 sees a zero when m = 1 and uses the second sweep on the last one and B. Otherwise it erases a one and uses the first sweep on 1 B.

For addition, state 43 changes the selected left delimiter to one. On earlier blocks state 2 erases the last one and 43 changes the delimiter to one. Their transformed string R replaces 0 1^k by 1^k 0 and satisfies 0 R = A 0. At the exterior blank, 2 writes a one and 4 erases the first bit of R 1^(m+1) B, necessarily one. The tail consists of the allowed pieces. The first sweep shifts the tail left, so the exterior one restores the whole transformed string farther left. The next exterior blank and 0 R = A 0 give the required register file.

The return scans the old pad and cell 0 to reach cell 1 in 26 on success or 27 on a zero subtraction. Success adds one pad cell. Failure preserves the pad. In each case the window is preserved across the excursion. These scans terminate on every finite file.

### Finite control and omitted branches

Each JSON row is a jump, stop, increment or conditional decrement. The reference indices for registers use L,Y,T,W,A,D,an obsolete counter,H,X. The replacement header removes that counter. In the reconstructed graph a decrement lists zero then positive destinations. An index of −1 flags a return outside the specification.

Starting from the window at site 18, verify.py follows the actual table until a jump returns, the stop is encountered or the first selector is reached. After a selector it substitutes only the proved arithmetic return, then follows each applicable continuation to the first dispatch. Repeated targets must agree on all 48 bits. The 2,278 distinct windows give 1,278 additions, 991 tests, eight jumps and one stop. The 3,265 checked returns comprise the additions, 991 zero and 988 positive exits and the jumps. Site 7 reaches the missing action after two defined moves.

To justify the three unspecified positive returns, propagate possible signs per register from the first frame. Union at joins, set positive on increment, set zero on a failed decrement and allow either sign after success. Follow only possible edges. This is an overestimate by induction on path length. It excludes positives at 6, 22 and 2308, the three off-list returns, and at 2309, 2320 and 2373, whose positive traces were checked anyway. It covers 2,275 sites. All 2,278 were decoded. The clean frame is on the actual path from the first frame.

### Shortened pushes

Put tri(n) = n(n+1)/2 and C(t,w) = tri(t+w)+w. The checker identifies 70 disjoint blocks by their entire ten-instruction signature. At local offset 4 the increment now targets W, at 7 the zero edge goes to the original continuation at 10, and 8 and 9 disappear. Neither graph admits outside entry into a block interior. All 71 incoming edges from outside the shortened blocks carry X=Y=0, including both entries to 2374.

For input T=t, W=w, drain W into X. Increment T once and transfer each X unit into both W and T. At offset 5, T=t+w+1 and W=w. Drain T=n to X. If n=0 exit. Otherwise discard one unit and transfer the remaining n−1 to W and T, returning with T=n−1. Descent adds tri(t+w) to W in total. The result is W=C(t,w) and X=Y=T=0, just as for the longer block which accumulated in Y. An incoming nonzero Y would invalidate the substitution. Loop backedges inside the block need no clean-entry hypothesis.

Thus the literal realizes the reconstructed register program for arbitrarily many dispatches. Every continuing dispatch takes positive finite time. Induction bounded by the time of any proposed finite halt also rules out an interior halt missed by this simulation.

## 3. Reading commands

Write (f(z),g(z)) for the inverse of C, S(z)=C(0,z). A stack with top t and tail w has code C(t,w). Empty has code zero. A positive bottom marker prevents loss of trailing zeros. At site 18 scratch A,Y,X is zero. Write (T,H,D,W)=(s,v,u,w) and use L as cursor.

When W is positive the header restores W and tests zero X. Sites 25–34 unpair L into tag and residual. Each cursor unit advances the inverse pair from (i+1,j) to (i,j+1), or (0,j) to (j+1,0). Subsequent field reads take f and retain g. The remaining register-to-command calculation is inherited as specified in IMPORTS.md.

* Tag 0 tests s+v=1 before popping. On equality it stops. Otherwise the new memory is (v,top w,u,tail w).
* Tag 1 reads x and puts q=u+x. If v=I(s,q) the result is (0,q,q,0::w). Otherwise it is (0,top w,q,tail w).
* Tag a+2 reads x,y. Put d=u+x, h=v+y, r the residual, and w′=A7(a,d,h,u)::Q(u,v)::s::w. If a differs from both h and d, return (0,0,0,G::A16::w′) with cursor r. Here G and A16 take arguments a,d,h. Otherwise take (Y,D)=(a,d) if a=h, even if a=d too, and (0,0) otherwise. Unpair r+S(Y) into (p,l). Return (0,A16,D+p,w′) with cursor l. The extra field is compulsory on either collision. Its bias is consumed while reading L.

When W=0 call this an exposure. Put e=H and m=L. The header clears T, sets it to one and drains H into T,A,L. Unpairing z=e+m therefore forces the last command with s=e+1, v=0, a=e−2+f(z), and argument stream g(z), since e≥2. D may be arbitrary. Initial exposure has e=2 and m=0.

## 4. The exact numerical calculus

All parameters are naturals. Write x→y for I(x,y)=4C(y,x)+4, Q(i,x)=I(x,i)+1, M(x,y)=I(x,y)+2, E(x,y)=I(x,y)+3 and ¬x for x→2. In the displays Q_i x binds its single displayed argument. Arrows associate to the right.

    A7(a,d,h,u) = ((a→u)→d) → ((d→a)→(h→a))
    A16(a,d,h)  = Q_d ((Q_d h→a)→a) → (¬(Q_d a)→h)
    R           = M(a,d)→M(a,h)
    A34         = (R→((M(d,a)→M(h,a))→E(h,d)))→E(h,d)
    V           = (a→M(d,h))→Q_a (a→M(d,h))
    B           = Q_d (Q_d ((M(d,a)→a)→a)→a)
    Y           = Q_h (Q_h (Q_a R→B)→a)
    P           = Q_d (Y→M(d,a))
    K           = A34→(V→Q_a (Q_d (P→(B→E(h,d)))))
    G(a,d,h)    = ¬K

Derivations start from 0, A16, A7 for u≤d and G for a≠d and a≠h. The rules infer q from I(t,q) and t, and Q(i,t) from t. Both uses of negation above have constant consequent 2. The target is 1. The case d=h is allowed.

At exposure only the pushed s=e+1 is untrusted. It is a positive bottom marker. Q(u,0) follows from 0, and the other new proof slots follow by the displayed rules. Until the marker is exposed, a successful detachment is justified by its two proof slots, and a failed one or a continuing shift removes one entry. The other commands preserve the invariant. Only a shift can stop, and it tests before popping. If two proof slots sum to 1, one is 1. Popping the marker causes the next exposure with e increased by one. Thus any actual stop yields a derivation of 1.

## 5. Why renewal reaches a forcing program

Each ordinary command with input k and output cursor l satisfies S(l)≤k, including biased collisions. This is the imported growth lemma. Since S(l)>l for l>0, eventually the cursor is zero unless there is an earlier halt or exposure. At zero only shifts remain, so a nonhalting attempt has a next exposure.

Given a proof of 1, take the uniform finite forcing script of IMPORTS.md. Prefix at least its length plus two reset commands with a=0 and x=y=1. Each resets the first three memory slots to zero and pushes five entries. The script pops at most once per command. Fold the command encodings from the right starting at zero, without successor increments. A shift packs C(0,r), detachment packs C(1,C(x,r)), and the last command packs C(a+2,C(x,C(y,r′))). Use r′=r on a miss. On a collision use C(a+1,r) minus S(a) if a=y, and C(a+1,r) otherwise. On the fitted script a=h exactly when a=y on these collisions. The deduction cannot truncate since C(a+1,r)≥S(a). Thus there is a raw fatal cursor u≥4 from any ordinary entry with the marker still hidden.

Here is the coverage argument for this particular header. Maintain m≤e+1. Then g(e+m)≤e since 2e+1≤S(e). For e≥5, tri(e−2)>e, so the first command has y<e−2≤a. It cannot introduce a bias. For e=2,3,4 starting with m=0 the triples (a,x,y) are (0,1,0), (3,0,0), (3,1,0). The residual after y is zero, and any first-test equality has zero bias. Hence these exposures stay clean if reached. Later residuals at the next exposure satisfy m′≤e by growth. This proves the invariant.

Set B₃(t)=C(3,t), r=u+3, L₀=3r+3, t₀=S(u), tᵢ₊₁=B₃(tᵢ), N=t_{L₀}. The forced command uses c=3 or 4 genuine projections of z=e+m. At z=N the short case leaves r triples of threes, a shift and u. The long case leaves r−1 triples and 3,3,0 followed by u. Each complete triple misses both guards. In 3,3,0 the preceding triple has cleared H and D, so a=1 differs from 3 and 0. The extra shift in the short case cannot expose the marker. Consequently z=N forces a halt.

For z=N−j with j>0 let k be maximal in 0 through L₀ with j≤t_{L₀−k}. The first k projections have field 3+j by C(3+j,t−j)=C(3,t)−j. Suppose there is a next exposure with residual m′. Superscripts on S below denote iteration.

* If k≤c, the first k projections leave t_{L₀−k}−j. The remaining first-command reads cost ordinary inverse projections without bias, and at least three pops are needed. Thus S³(m′)≤t_{L₀−k}−j.
* Otherwise write k−c=3b+s, 0≤s≤2. The b triples all miss since 1+j<3+j. Measure from **before** the incomplete triple, at field k−s. If s>0 that next command costs at least one S decrease and pushes at least three entries. There are also at least 3+5b earlier entries to remove. Hence
  `S^(3+5b+4·[s>0])(m′) ≤ t_{L₀−k+s}−j`.
  Measuring after the s matching fields could incorrectly ignore a bias.

For k<L₀ use B₃(t)≤S²(t) for t≥4, so t_{L₀−k+s}≤S^(2s+2)(t_{L₀−k−1}). Take s=0 in the first case. The available exponents suffice and m′≤t_{L₀−k−1}<j by maximality. For k=L₀ there are b≥r−1 triples and t_s≤S^(2s+1)(u). The exponent leaves at least u further decreases, forcing m′=0<j. Thus e+1+m′≤N. Starting at e=2,m=0, induction on N−e forces a halt. All operations and inductions use finite codes in T.

## 6. Numerical conclusion

Apply the two logical implications of IMPORTS.md. Under Con(T) this table never halts. For each standard b, T verifies the particular finite nonhalting prefix through b+1 by literal calculation. A proof of U(159,b) would therefore prove divergence by determinism. By the internal implication this would prove Con(T), contradicting Gödel’s second incompleteness theorem. At any larger standard size append inaccessible working loops and redirect the separate halt label as needed. Induction on time preserves the trace, giving the same argument.

This also excludes proof of the true numeral equality and proof of divergence of this witness. It leaves open a proof of a false positive halting claim under mere consistency. Arithmetic Σ₁ soundness would exclude that too. Proving existence of some bound is a different question. No output-score claim or optimality claim is made.
