# PRA145 controller and transfer audit

The 145-state table passes the independent replay. It moves the iteration step from position 1 to position 6 of the PRA146 word. This gives an elementary renumbering of proofs. The order also changes the physical computation. The replay below checks the new order directly, including startup, all instruction sites and both branches of each possible test.

## Reproduce

Run `python -B -I -S check_pra145.py path/to/PRA145` with Python 3.10 or later. Optionally append a second directory containing the PRA146 files. The script reads ASCII data with CRLF normalized to LF. It has no dependencies outside the Python standard library. Both modes passed. The optional directory is unnecessary for checking the arithmetic permutation since the script generates both word files from the formulas.

| PRA145 input | SHA-256 |
|---|---|
| machine.tm | `c8576df4e9f3b83f3e6270d54605b1b6dcf455468f9a0c36cbe2b615524ea165` |
| word.txt | `b55edcff1b14adc57919d620c528a9d115c63ca53a208f905725ccc9951fb03f` |
| selected.layout | `25fa750eb842276b373afaab9a6b68b4cc81fac9c9c18f47273fe060670c177d` |
| replay.json | `c8f77166e2ed7e0eace760d92b3fdcc45b50913e3b93d3e69497de5a4901b86f` |

The PRA146 comparison uses machine `d38a4f8100965d4dfc0aae791554dff9209ef6dc56b89d6d35446138187a4867` and word `630cec9d2eded9cbf5f87ba70a4e01a02abfd4bf2d7a8e67621ac88f9190fc15`. The script rebuilds all 290 new transitions using the [Fusion template](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/engine/template130.tm). It checks the numerical replay data, treating `extra` as an annotation of the search. Without consulting hashes, the path analysis rejects the other machine's word and five deliberately wrong transitions. The boot test also rejects the other machine's clock and a cut one move early.

## Rule permutation

Use $p(x,y)=(x+y)(x+y+1)/2+y$ for list coding, $I(x,y)=2p(y,x)$, $E(x,y)=I(x,y)+1$. Use $I$ as the equality atom and $E$ as implication in formula position. In point or map position put
$$
 P(x,y)=E(x,y),\quad f[x]=I(x,f),\quad Sx=1[x],\quad
 H_c=E(0,c),\quad T_c=I(c,0),\quad h=T_c[0].
$$
Write $L(x)=c[x]$, $N(x)=T_c[P(b,x)]$, $C(c,a)=I(a,c)$, $Z(a,c)=E(a,c)$, and $D(x,y,z)=0[P(y,P(x,z))]$.

| PRA145 | PRA146 | Formula |
|---:|---:|---|
| 1 | 2 | $L(h)\doteq D(L(0),L(Sh),L(b))$ |
| 2 | 3 | $c\doteq b\to a[c]\doteq a[b]$ |
| 3 | 4 | $T_c[P(b,0)]\doteq b$ |
| 4 | 5 | $c\doteq a\to P(b,a)\doteq H_c[b]$ |
| 5 | 6 | $C(c,a)[b]\doteq L(a[b])$ |
| 6 | 1 | $N(Sa)\doteq L(N(a))$ |
| 7 | 7 | $b\doteq D(a,a,b)$ |
| 8 | 8 | $c\doteq b\to(c\doteq a\to b\doteq a)$ |
| 9 | 9 | $P(a[b],c[b])\doteq Z(a,c)[b]$ |

The premise counts are $0,1,0,1,0,0,0,2,0$. Every row requires $c>0$, and only row 9 also requires $a>0$. On lines using a row, replace the PRA145 row number by its entry in $(2,3,4,5,6,1,7,8,9)$. The inverse table is $(6,1,2,3,4,5,7,8,9)$. All terms, guards, line indices, earlier references and the seed remain identical. This changes each delimited unary row field by at most five bits. Bounded induction on the lines proves in EFA that every numerical conclusion, including the alarm $2=I(0,1)$, is derivable for one ordering exactly when it is derivable for the other.

In particular the derivability relation $x\,R\,y$ on names, defined by derivability of $I(x,y)$, is unchanged. The relation of possessing a common positive source for two such edges is unchanged too. The entire quotient argument therefore transfers by this renumbering. A line for the old iteration rule now uses row 6. The gate, compatibility, base case, section and composition use rows 1 through 5 in that order. The raw-zero lift through $V(x)=T_1[P(x,0)]>0$ uses row 3, and row 8 implements the common-source inference.

## Physical replay

The H3 tree `((Z(C*))+)` has its one-child first. The four leaves still give `ZC*+`. The layout uses entry 56, header 7, reset 33 and a separate comparator. Its 51 decoder states, comparator and 93 retained states give 145 working states. The sole halt edge is $44,0\mapsto0,L,145$. Every working label is reachable in the directed transition graph if read bits are freely chosen.

| Checked quantity | PRA145 | PRA146 |
|---|---:|---:|
| Blank launch moves | 430128 | 433098 |
| Nonterminal instruction sites | 2044 | 2044 |
| Distinct issued windows | 1847 | 1847 |
| Merged phase cases | 3006 | 3006 |
| Sum of window moves across the cases | 388345 | 401191 |
| Maximum window moves per phase | 351 | 351 |
| Cached phase inputs for the separate mask test | 2808 | 2808 |
| Issued site/window/mask triples | 140160 | 140160 |
| Position of the largest launch output | 82 | 83 |

The full cut tapes agree. In coordinates with starting head 49, the head is at 39 in state 127. Cells 0 through 49 contain the forty-bit expansion of $2^{40}-1-598$ followed by `1000101011`. To the right come `001` and blanks. Reading left from cell $-1$ gives $1^{443}00$, then $1^{v+1}0$ for each $v$ of
$(O,T,R,B,C,L,S)=(0,0,9,0,30,0,49)$, then blanks. There are 579 marks and $W$ is absent.

All thirteen local tape identities and the selector scans of §2 of *Elementary bounds for three Fusion proof searches* hold. Use its §3 graph with the nine words in the new order, entry 32, first cursor test 0 and the cut above. Both tables give 2044 success returns, 961 failure returns, 3034 selector visits and one terminal route. Extra tests of $L,C,O$ occur 24, 2 and 3 times, with at most two in a phase. Each such test sees a forced zero. The separate bit-mask traversal includes the simultaneous possibility of emptying $S$ at installation of $W$.

At entry, `C*+` gives $E(0,30)=931$ above tail 49 with no saved zero. Each of ten blocks, using $(a,b,c)=(a,0,40-a)$ for $a=9,\ldots,0$, has its own permuted list of nine outputs. The script checks all 90 values against the blockwise permutation. Maximum bit lengths per row are $688,44,43,86,43,86,56,44,45$. The first 88 values have minimum 342 at index 88. These lengths concern individual outputs. At 40 the forced comparison discards $F_{90}=29006453860414$ and caches $F_{89}=8792894377683$. Positions 8 and 9 are fixed by the permutation.

At the first test of the absent $W$, padding and $S$ are positive. The installation is the successful decrement of a virtual cursor one with the packed list already decreased by one. For $y>0$, $p(x,y)-1=p(x+1,y-1)$, so the 88 surviving values and header each increase by one and the tail becomes $48=p(6,p(2,0))$. Mode zero observes zero. Ninety nips observe the shifted values, 932 and six. The final pop exposes two to reset before observation. The regular search begins at cursor two, hidden bottom three, empty ordinary list and zero top, cache and parameter.

## Elementary time and proof bounds

The new clock must use the recomputed launch and the actual permuted graph. A rank-$k$ command emits $m=9(k+1)$ values. The last expression contains C, hence $F_m\ge h+k+1$ at entering cache $h$. The forced comparison fails, discarding the only possibly unlicensed output. Pointers to derivations or $E(0,\cdot)$ wrappers justify the remaining live items. A flag observes the even value two, so its pointer gives a proof line. Extraction at a first halt after $t$ moves uses at most $t+1$ lines and fields at most $t+2$, using the actual row numbers above.

For compilation, take $r$ in PRA145 order. To request an old PRA146 row, first apply the inverse permutation. Issue rank $a+c-1$ with immediate $b$ after clearing. The desired position is $i=9(c-1)+r$ among $m=9(a+c)$ values. The guard gives $i<m$. Use $m-1-i$ nips, promotion and $i+1$ nips. A sweep has one rank-zero row command and eight nips. Clearing, promotion, one row, detachment overhead and final detection cost $19,10,m+30,21,11$ commands respectively. For proof code $d$ in this order the earlier bounds
$$
 L_*=64(d+2)2^{d+1},\qquad K=2^{2^{d+6+6L_*}},\qquad N=8K^4
$$
suffice. No estimate on the original code of a differently numbered proof is needed. Synchronization supplies $9(k+2)$ ordinary entries for the serialized word at cursor $k$.

The register size with virtual $W$ starts at 105. The 140 letters give 142 stages per block. Launch costs $3+10\cdot142+2+3+90\cdot2=1608$ stages. Epoch cursor $x$ permits at most $2x$ blocks, $18x$ new ordinary items and $19x+1$ commands, hence $7(19x+1)+142(2x)=417x+7$ stages. Allow $36N+200$ positions for partial lists. With $J=2^{11}(N+1)^2$ and $Z=2^{2^{3+26J}}$, the stage estimate of *Elementary bounds* gives at most $Z^2$ counter instructions. The file parameter is bounded by $523+Z^2+Z\le2Z^2$, with at most three file requests per phase. Thus the binary time is bounded by
$$
430128+(Z^2+1)(351+192Z^2)\le Z^6 .
$$
These substitutions into the bounded inductions of the controller proof give $\mathrm{EFA}\vdash\mathrm{Halt}(M_{145})\leftrightarrow\mathrm{Alarm}_{145}$.

## Logical dependencies

The comparison with *Primitive recursive arithmetic in 147 states* (December 20, paper.tex SHA-256 `3d2bce3fc7ab576b9b94f8bc07a694ec0abcc15459ce3ae35325436d7c724f0b`) has two mathematical changes before the permutation. The nested pair in $D$ is reversed, and the iterator base requires a positive label. With numerical pairing $\pi=E$ the map at zero must return $z$ on $\pi(y,\pi(x,z))$ when $x=y$ and $x$ otherwise. One may keep $g(\pi(b,0))=b$, taking zero elsewhere. The two domains are disjoint. The gate witness works for every last argument and the transport through $V(x)$ uses a positive label even at $x=0$.

With the positive alias $d_0$ of map zero and identity $i_0$, represent $D(A,B,F)$ pointwise by $C(d_0,Z(B,Z(A,F)))$. With $\ell=T_{i_0}$, the right projection $r=C(d_0,Z(\ell,i_0))$ gives $r[P(a,j)]=D(a,\ell[P(a,j)],j)$. The diagonal gives $j$ when the left projection gives $a$, including the initial $0,S0$ cases needed before full projections. These are the same calculations as for PRA146 with their rule numbers translated.

Under the finite-diagram and dispatcher lemmas used in that paper, EFA proves divergence equivalent to ordinary PRA consistency. For $S$ among PRA, $I\Sigma_1$, $\mathsf{RCA}_0$ and $\mathsf{WKL}_0$, the transfer uses the external syntax translation to PRA consistency and a fixed proof in $S$ from divergence to $\mathrm{Con}(S)$, including the cited conservation result for stronger systems. Pad the new table by $n-145$ states and rename its halt. In $\mathrm{EFA}+\mathrm{Con}(S)$, numeral verification of survival through $m$, any proposed $S$-proof of the numerical upper bound, and the fixed implication would give an $S$-proof of $\mathrm{Con}(S)$. Its verification and formalized second incompleteness give a refutation. Hence no such upper-bound proof exists for $n\ge145$. The executable checks finite inputs and computations. These unbounded arguments rely on the stated mathematical results. Excluding a proof of false halting by soundness would require an additional hypothesis.
