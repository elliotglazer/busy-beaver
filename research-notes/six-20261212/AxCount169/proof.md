# Full Rosser Counting with 169 working states

[Machine](machine.tm) · [Source](source.sites.json) · [Numerical argument](LOGIC.md) · [Replay](verify.py) · [Physical audit](audit169.py)

Let $C$ denote pure New Foundations with full Rosser Counting, using its native Frege naturals and ordinary first-order proofs. For the usual blank-tape, two-symbol, step-count Busy Beaver function the result is

$$
\mathrm{EFA}+\mathrm{Con}(C)\ \vdash\
\forall b\ \neg\mathrm{Pr}_C\bigl(\ulcorner\mathrm{BB}(169)=\dot b\urcorner\bigr).
$$

The proof also excludes proofs of numeral upper bounds. The [separate consequence for Zermelo theory](LOGIC.md#numerical-consequence) requires the stronger hypothesis $\mathrm{Con}(C)$. The proof uses the same interpretation results and manuscript-level mathematical inputs as the [170-state argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#full-counting). The machine construction, source comparison and controller closure have executable finite checks. The arbitrary-size induction and numerical independence argument are written proofs. No minimum state count or complete formal verification is claimed.

## The change that saves a state

Write $T$ for the tester and $F=TT$. The old numerical detector emitted the fifth scheme $F=a\to(a(ab))T=ab$. Replace it by

$$
Fa=b\ \longrightarrow\ (Fb)T=b.
$$

The counted chart validates the new scheme by substitution in $(F(Fa))T=Fa$. Conversely, setting $b$ to the code of $Fa$ makes the premise reflexive. The K and Euclidean rows supply this reflexivity with two detachments. One further detachment gives unconditional readback for every raw term. Both parameters are available in the retained fifth position. The [logical proof](LOGIC.md) establishes the resulting two proof transformations, including the parameter schedule, the elementary bound in the positive direction and the native consistency implication.

The abstraction head in the sixth scheme is $FT$, whose code is 3. Constructing 3 by three increments of zero gives a second, numerically exact simplification. Together the changes allow the decoder to reuse states in different address contexts. For example, using the pre-compaction labels, state 105 can send a left child to a single increment in one context and to a longer formula fragment in another. A rightward excursion can consult earlier address bits, then return and decode the child. The chosen tree groups adjacent tokens to make these alternatives available. The verification checks the literal table without assuming the proposed parse describes each physical decoding step.

Apply the 25 [edits](edits.json) to the [December 2 predecessor](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181). Key $2q+b$ specifies state $q$ on input $b$. Value $4r+2w+d$ writes $w$, moves left for $d=0$ or right for $d=1$, and enters $r$. Only states 121 through 135 have altered rows. Graph reachability now omits exactly working state 120. Delete that state and decrease every higher label by one, including the halt label.

The resulting [338 rows](machine.tm) specify state, input, output, direction and destination. Start in state 0 on a two-way infinite all-zero tape. Working labels are 0 through 168 and the separate halt label is 169.

## From instructions to postfix operations

The pinned archive contains another archive for 171 states, then one for 173 states. In the latter, the contextual program has 2,609 sites and the original program has 3,397. [The source checker](source_binding.py) reconstructs their ordered binary instruction trees. After resolving the finite pure jumps, both have the same ordered graph of 2,346 arithmetic vertices, with equal operands, branches and entry. A clear loop takes one conditional decrement per visit. Each positive branch returns to the same vertex.

Use zero-based program counters throughout. Regroup and change the consecutive subtree with prefix `0110101011110101100`. The interval $[667,1938)$ becomes $[667,1861)$. The sole entering edge is the zero branch from 664 to 667. The 1,338 sites outside the interval keep their exact instructions and paths. Their targets agree after subtracting 77 from addresses at or beyond the old end. Each token's internal graph, including the pure jumps, is a translated copy of a fixed block before the edited interval. All exits of a token fall through to the next boundary. The layout in the checker and the following reference blocks reconstruct the new source byte for byte.

| Token | Predecessor start | Sites | Effect |
|---|---:|---:|---|
| Z | 296 | 14 | Push zero |
| A | 528 | 19 | Push R0, the countdown |
| B | 370 | 19 | Push R6, the accumulated parameter |
| C | 310 | 19 | Push R4, the cache |
| Star | 348 | 20 | Combine the two top entries |
| Plus | 366 | 1 | Increment R5 |

Here is a direct check of the arithmetic contracts. Write $D(n)=n(n+1)/2$ and $P(x,y)=D(x+y)+y$. R5 holds the top, R2 encodes the remaining stack by $P$, and R3 and R7 are zero at token boundaries. When Z begins with top $x$ and stack $s$, its first four sites transfer $x$ to R3 and $s$ to R5. The next loop transfers each unit of R5 to both R7 and R3. If R3 is positive, decrement it, increase R7 by one and transfer the remaining R3 to R5. Repeat. The first pass deposits $s$ followed by one if $x+s>0$. The ensuing positive passes and final zero pass give a total of $s+D(x+s)$ in R7, as follows immediately by induction on $x+s$. The last transfer puts this in R2. A, B and C then copy their argument into R5 via R3, restoring the donor.

For star, let R2 initially be $P(x,s)$ and R5 be $y$. In its first seven sites, after $i$ decrements of R2 and the corresponding loop bodies, R3 and R7 give the unique $u,v$ with $P(u,v)=i$. A positive $u$ changes to $u-1$ while $v$ increases by one. At $u=0$, the next pair is $v+1,0$. Thus exhaustion leaves $x,s$. The next transfer restores $s$ in R2. The triangular loop from the Z block now produces $P(x,y)$ in R7, which is doubled into R5. Plus increments R5 directly. In particular, all these loops terminate on arbitrary natural inputs and restore the scratch registers.

The changed interval has 93 tokens in place of 96. The [raw syntax check](logic_check.py) reads the K and Euclidean rows, the new fifth row and the sixth head from their actual program counters. It expands the postfix operations with symbolic parameters and checks the three detachments for an arbitrary symbolic input. See [the formula calculation](LOGIC.md#what-changed). The changed proof payload can affect later control flow. The two machines need not have the same sequence of arithmetic calls.

## The blank-tape run and unary engine

From the standard source seed, ENUM R1 is one and the other eight registers are zero. Exactly 114 source instructions, including 103 arithmetic operations, take the source to PC 3 with LEFT R3 and OUT R7 equal to two and everything else zero.

From blank, after 64,169 moves the machine has head position $-7$ and program root 167. Taking this head as relative zero, the window runs from $-42$ through $8$. The complemented address for path `0001010` starts at zero and extends leftwards. The remaining cells through $-42$ are ones. The eight right-hand cells hold `01111100`. There are 133 extra ones to the left of the window, followed by two zeros and the unary blocks in order $(4,3,7,6,0,2,8,5,1)$. Each value $v$ is represented by $v+1$ ones followed by a zero going left. The replay checks all 192 marked cells against the complete support of the frame for PC 3. Neither infinite tail is assumed from a finite sample.

Use the 56 engine identities verified in [the physical audit](audit169.py), with the induction in section 4 of `Proof_of_Simulation.txt` in the nested 173 archive. The identities comprise both arms in states 1 through 27 and the read-one arms of scanners 28 and 29. For zero-based slot $i$ the selectors are $9+i$ for increment and $19+i$ for decrement. Their loops cross arbitrary strings of ones, descending once per zero. Two zeros of the gate and $i$ separators select the slot. Increment propagates its displaced separator through the remaining blocks to the blank exterior. Positive decrement removes one body unit and plants the return marker. The return induction moves that marker across a body one in five moves and across a separator with the compulsory one in four. A zero decrement follows the separate zero return, scanning the preceding blocks unchanged. These local identities extend by induction on each length and the list of blocks. Each success adds one padding cell, a zero return preserves padding, and both scanners cross the padding by their read-one loops. The window survives unchanged and the return enters its left edge in state 28 for success or 29 for zero.

## Finite controller closure

A 42-bit address can extend from index 42 through index 1 in the 51-cell window indexed left to right. The audit verifies the engine boundary on every actual issue, including temporary operations. Index 0 is always one. In the two gate visits with a zero at index 1 the selected register is R3, the second physical slot. In particular the last slot always has both leading ones.

Start with the verified PC 3 frame. Follow literal rows inside the window until the first engine request or the required comparator entry. Every read must stay in the window until the exit. The expected source operation is obtained after contracting the pure jumps, whose rank is at most two. At a matching operation, record its source index together with the exact physical word. The first occurrence enqueues all possible arithmetic outcomes on that word with their respective return scanners. Repeated pairs need no further expansion because the ensuing checks use only the word, source operation and branch information.

A finite data-flow calculation starts with no assumed zero registers at PC 3. An increment forgets zero for its operand. The successful decrement branch forgets it too, and the failing branch adds it. At joins take intersections. A known-zero operand excludes its positive branch from this calculation. These sets are sound by induction on source visits. The immediately preceding branch may also supply a zero fact. The audit permits extra tests only on registers thereby known to be zero. One temporary increment may be pending. In that case the stored value of its register exceeds the source value by exactly one. A matching decrement must succeed and discharges that difference. No temporary difference is allowed at a source operation or the comparator.

| Checked quantity | Result |
|---|---:|
| Source sites | 2,532 |
| Arithmetic vertices, including comparator | 2,277 |
| Ordinary arithmetic vertices covered | 2,273 |
| Distinct ordinary vertex and word pairs | 2,273 |
| Controller phases | 3,298 |
| Ordinary issues, counting repeated arrivals | 3,296 |
| Exact comparator entrances | 2 |
| Temporary increments and matching decrements | 42 each |
| Extra zero tests outside comparator | 42 |
| Window moves outside comparator | 506,004 |
| Longest such phase in window moves | 445 |

The comparator comprises PCs 2513 through 2518, with unique external entry at 2513. The physical tests below use $+$ for successful decrement of CACHE, $0$ for a failed one and $L$ for a failed decrement of LEFT. LEFT is proved zero at entry.

| CACHE | Physical tests | Endpoint |
|---:|---|---|
| 0 | $0,0,0,L$ | PC 2519 |
| 1 | $+,0,0$ | PC 2519 |
| 2 | $+,+,0,L$ | PC 2519 |
| 3 | $+,+,+,0$ | Halt |
| At least 4 | $+,+,+,+,L$ | PC 2519 |

The last case forbids any further observation of CACHE before the join. The actual residual is preserved. At PC 2519 the source clears that residual by repeated decrements. These are exactly the source outcomes through the comparison, including the data passed to the following clear. The closure continues at the canonical PC 2519 frame.

Induction over the completed phases, using the unary proof at each request, now gives halting equivalence with the modified source from its standard seed. In a supplied finite history, the lengths inspected by the inductions are bounded by the visited interval plus the fixed frame size. Each completed ordinary phase consumes at least one move. Thus the list of source actions reconstructed from the history has elementary size and can be checked by bounded induction. The [numerical argument](LOGIC.md) uses this fact in EFA and uses the opposite simulation in the native arithmetic of $C$.

## Reproduction

Use standard Python 3.10 or later with assertions enabled. Obtain `NF_AxCount_170_Verification_2026-12-02.zip` from the verification directory of the [pinned December 2 release](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181). From this directory run

```sh
python -B verify.py /path/to/NF_AxCount_170_Verification_2026-12-02.zip
```

The verifier checks the archive SHA-256 before reading the nested data. It executes no code from any archive. It reconstructs the machine and source, checks both graphs, runs the physical audit and symbolic readback check, and compares the outputs with [the full receipt](verified.json) and [the physical receipt](audit169.json). The physical check alone runs with `python -B audit169.py` and needs no external archive. Preserve LF bytes in the machine and source.

| File | SHA-256 |
|---|---|
| December 2 input ZIP | `252e28a8a59d7d24d864b379c4786fbd24128f7212636a30401b3a7c8bcd606d` |
| machine.tm | `7e1a2ea040568b56a77a43bac73dafb892dff79fbfa5c3a2422b7a0a644a9e1b` |
| source.sites.json | `3996f21bd7b1d3fd7dda2285e1e0d7603ba245b3237ba86990be620b3f93a7ab` |

The inherited unary engine's [license notice](LICENSE.ZF_ENGINE.txt) is included.
