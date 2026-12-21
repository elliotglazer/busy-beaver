# Independent audit of the 149-letter ZF Fusion table

The new table ties R. Gutin’s ZF145 at 145 working states.
It does not by itself improve that numerical bound. The shorter
storage equation and the state sharing both pass the checks below.
The script covers the finite data. The unbounded arguments are
mathematical and use the proofs in *Elementary bounds for three
Fusion proof searches*, [ZF145.tex](../fusion-audits-20261221/ZF145.tex) and [TwoReads.tex](TwoReads.tex) with the
changes specified here.

## Reproduction

Run with Python 3.10 or later and assertions enabled.

~~~
python -I -B -S check_zf149.py DIRECTORY
python -I -B -S check_zf149.py DIRECTORY --template FUSION/engine/template130.tm --compare FUSION/machines/ZF145
~~~

The second line adds comparisons to Gutin’s tree at revision
`149f332fb84dfb1ba59ae2cac7aed308d2e6c690`. Neither command imports upstream
code. The first requires just the following three LF files in DIRECTORY.

| File | Bytes | SHA-256 |
|---|---:|---|
| machine.tm | 3589 | `e642c4c3c5e6473ecc0b6855578a36cccf3b4d2467642e6daa7f33e0218eacb9` |
| word.txt | 157 | `5fd2f57e992774b406b3cce5e2ce0f492daab132c119ecdec5afbacbaf491337` |
| selected.layout | 786 | `9d19a48d4182b11f9a492676ca11142a073e714b4d46e133605b7d12358c643b` |

The checker normalizes CRLF in memory. Its optional `--variant` mode
retains the exact word and the file, port and checkpoint conventions,
accepting a new decoder with a separate comparison state, at least
131 total working states, a phase budget of 351 and at most two extra
tests per phase. Use `--steps` for a different checkpoint time and
adjust the mathematical clock if necessary.

Run `python -I -B -S test_mutations.py` in the release folder for eight negative tests. Four change a template port. The others check an earlier cut, a reduced phase budget, a parameter interchange and a row interchange. All eight were rejected independently of the top-level digests.

## Decoder and physical control

The verifier parses the binary tree, follows every signed wire along
the actual prior bits, checks the reset paths, and verifies the state
numbering and all 290 transitions. A separate arithmetic assembly runs
the table against the word without using the proposed layout. This is
important because the local letters A and B both lead to physical 69.
The only halt is $44,0\mapsto0,L,145$. All states are reachable
in the directed state graph.

| Quantity | Original | New |
|---|---:|---:|
| Letters | 165 | 149 |
| Distinct internal subtrees, program alone | 60 | 60 |
| Distinct internal subtrees with header | 61 | 61 |
| Left / right slots | 30 / 33 | 31 / 35 |
| Merged pairs for an identical subtree | 2 | 5 |
| Merged pairs of different subtrees | 10 | 10 |
| Branches looking back 0 / 1 / 2 bits | 264 / 49 / 21 | 219 / 83 / 0 |
| Physical decoder states including reset | 51 | 51 |

A slot is a subtree with an incoming bit. The 15 new merged pairs occupy
local states 6, 7, 8, 9, 10, 19, 20, 22, 23, 27, 28, 30, 32, 33 and 45.
Of those, 6, 7, 9, 23 and 32 reunite both copies of one subtree.
Thus $66-15=51$. Add comparison state 144 and 93 template state
labels. Among their 186 transitions, 180 are unchanged from the
130-state template. Five ports at 40/0, 61/1, 63/1, 117/0 and 120/1
are rewired, and 44/0 has the new halt label. Compared directly with
the published ZF145, the retained labels differ on 61/1, 66/1,
67/0 and 67/1. The new table uses the original template’s values
on the last three.

At move 432506 the head is at −10 from the origin, state 127. The
whole tape has 581 ones, padding 444, the seven slots
$(O,T,R,B,C,L,S)=(0,0,9,0,31,0,49)$, address 342 and suffix
`1000101011 001`. The checker verifies all scan transitions and the
thirteen file tiles, plus another valid stopping point for installation.
The file induction of the controller proof gives the identical
$32F$ bound on an arbitrary request.

The letters A, B, C, Z, star and plus occur 16, 18, 20, 13, 59
and 23 times. They use $54\cdot15+13\cdot10+59\cdot17+23=1966$
sites, with 138 fixed sites. The 1118 increments and 986 tests yield
$1+1118+2\cdot986=3091$ phases on 2104 sites with 1902 distinct
issued windows. Each incoming arc reproduces the same full window for
its target site. An extra decrement is checked against the incoming
positivity bound before merging. There are 30, 2 and 3 such tests on
L, C and O respectively, giving 3125 selector visits after removing
the one halt phase. A second count keeping supports separate gives
140156 distinct nonterminal instruction/support pairs.

There are at most two extra tests in a phase. A longest phase starts
at address 246 with return state 25. At moves 113 and 236 it tests L
and C at addresses 2806 and 1270. Both fail. At window move 351 it
issues the required B test at address 2294. The window clock excludes
the intervening file operations.

## Launch and elementary clock

The first ten blocks at $(a,0,41-a)$, $9\ge a\ge0$, give
$\min_{i\le78}F_i=1732986632043$, $F_{79}=8875385371731$,
$F_{80}=8813841726141$ with maximum bit length 693. The last
comparison fails. After the pop the positive stack holds 78 entries
and header 993 on tail 49. The first W test succeeds for virtual
one and installs physical zero. Decreasing the stack by one increments
the 79 entries and leaves $48=P(6,P(2,0))$. Mode zero observes zero,
then 80 nips observe the shifted entries and six. Reset hides two and
gives cursor two and bottom three. This verifies the launch assumptions.

The companion’s literal theorem names the old tables. Its proof
specializes here because the files, routes and launch satisfy the
same hypotheses, the guard is on row 8 with C present, and the
premise counts remain $0,0,0,0,0,1,1,2$. The stack, comparison and
synchronization arguments are unchanged. A block costs at most 151
stages and launch at most $3+1510+2+3+160=1678$. Epoch $n$
at cursor $x\le2n$ costs at most
$7(17x+1)+151(2x)=421x+7\le842n+7$. Thus keep
$$
 J=2^{11}(N+1)^2,\quad Z=2^{2^{3+26J}},\qquad
 432506+(Z^2+1)(351+192Z^2)\le Z^6.
$$
The same growth estimate applies since each comparison retry restores
the stack and decreases the entering size. With proof code $d$ take
$L=64(d+2)2^{d+1}$, $K=2^{2^{d+6+6L}}$, $N=8K^4$.
The proof-word construction and occurrence diagonal therefore give a
trace by $Z^6$. Conversely a halt at $t$ yields a proof with at most
$t+1$ lines and fields at most $t+2$ by the pointer argument.
These bounds allow bounded induction in EFA for both directions.

## Exact logical substitution and consequences

The ordered lengths are 39, 23, 15, 11, 16, 16, 16 and 13. Rows 2–8
are byte-identical to the original. In row 1 alone the free parameters
$a,b$ exchange roles relative to TwoReads.tex. The exact law is
$$
 d=Q(c),\quad s=T(d,Q(a)),\quad v=T(T(d,b),a),\qquad
                 T(s,b)\sim(0[c,a])v .
$$
Both parameters range over all naturals. The forward reader retrieves
$\sigma_{ca}$ from the larger table and the field $p_a$ from
the second table. Its finite word is
$\sigma_{ca}::w_{K_c}(p_a)$. Hence on input $p_b$ it returns
$\sigma_{ca}(J(J(K_c,p_b),p_a))$, exactly the required value.
Finite words over the self-maps of the active set form a set.
All cells are printed using earlier action graphs, with the same
elementary syntax bound and elimination of constructibility.

In the converse take $t=p_a,\ g=F_a,\ y=p_b$. The point and action
independence argument applies with these names. For one $d$ per
definable $f$, each $t,g$ has $s\in B_d$ satisfying
$T(s,y)=T(f(h_t(y)),g(h_t(y)))$ at every $y$, where
$h_t(y)=T(T(d,y),t)$. For $v=h_t(y)$ this gives
$B_{f(v)}\subseteq C_{d,y}$. The slice index here is **$y$**.
Use the five-field code and the fixed test
$$
 x\in B_a\ \land\ \exists y\ (h_t(y)=x\land T(s,y)=r_1).
$$
These changes to images, products, fibres and subset codes are the
ones proved in TwoReads.tex. The bisimulation argument including
Regularity and the uniform satisfaction arguments for all coded
Separation and Replacement instances then apply.

For $S=\mathsf{ZF},\mathsf{ZFC}$, EFA plus ordinary
$\operatorname{Con}(\mathsf{ZF})$ excludes an $S$-proof of
$\mathrm{BB}(n)\le b$ at all numerals $n\ge145,b$.
For predicative NBG with global choice use
$\operatorname{Con}(\mathsf{NBG})$. The internal argument uses a
Henkin model of ZFC plus V = L and its ambient definable classes.
It supplies a fixed proof of divergence implying the relevant
consistency. It does not establish an elementary elimination of
class quantifiers over EFA. The padding, bounded-prefix printer
and formalized second incompleteness steps of ZF145.tex therefore
apply with exactly those hypotheses.
