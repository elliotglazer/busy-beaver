# Zermelo set theory in 212 working states

[Z212.tm](Z212.tm) has 424 transitions on a binary tape, with working labels 0 through 211 and halt label 212. It starts in control 0 on the two-way blank tape. Its SHA-256 is `0c8a40c3ac3e2cd171536565c639dbbbf4daa410e3e5473adbe128258714086b`.

Let $Z$ denote ordinary first-order Zermelo set theory including Infinity, Foundation and full Separation. For the maximum first-halting time on the indicated machines, the paper result is

$$
\mathrm{EFA}+\mathrm{Con}(Z)\ \vdash\
\forall b\ \neg\mathrm{Prov}_Z(\ulcorner BB(212)=\dot b\urcorner).
$$

This uses the [ordinary proof and numeral conventions](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/efa-row-bounds-20261129/README.md) and the [Z219 proof transformations](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/efa-row-bounds-20261129/Z219-Z2-245.md). The numerical result assumes only the ordinary consistency of $Z$ over EFA. The executable part verifies the change of machine. The proof-search interpretation and metatheory remain manuscript arguments.

## Reproduction

Run `python -B check.py` from this directory in a checkout that includes [the Z219 donor](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/sat-z-update-20261128/README.md) in `research-notes`. For a separate copy, run `python -B check.py /path/to/research-notes`. The checker uses the Python standard library and the repository's Z219 and Z222 sources, including their existing dependencies. [Checker](check.py) · [Expected result](verification.json)

The checker regenerates the Z222 and Z219 donors, applies the ten edits below, compares all exported bytes, and replays the resulting literal table. It also checks that changing the first write, corrupting an auxiliary register scan, or diverting the halt edges fails the corresponding comparison.

## Construction

Use Z219's state numbers throughout this paragraph. The key change is to start at 2, whose zero branch now writes 1 and moves left to 8. Control 0 can then serve the decoder in place of 198. The rewrites around 167, 212, 216 and 218 bypass 181, 201, 214 and 215, leaving 200 without any surviving incoming edge. In the resulting 213-state table, the zero branch of 1 and the one branch of 2 are unused in startup and the source windows. Both controls lie outside the register routines. Combine them by directing the remaining inputs of 1 to 2 and using 1's one branch at 2.

| Old state | Read | New write | Move | Old target label |
|---:|---:|---:|:---:|---:|
| 0 | 0 | 0 | L | 197 |
| 2 | 0 | 1 | L | 8 |
| 2 | 1 | 1 | R | 17 |
| 158 | 1 | 1 | L | 2 |
| 167 | 1 | 1 | L | 213 |
| 182 | 0 | 0 | L | 2 |
| 199 | 0 | 0 | L | 0 |
| 212 | 1 | 0 | L | 69 |
| 216 | 1 | 1 | L | 164 |
| 218 | 0 | 0 | R | 77 |

Delete 1, 181, 198, 200, 201, 214 and 215. Number old 2 first, then all other retained controls in increasing order, including old 219 last. Apply this numbering to sources and targets. No post-start convention or preloaded bits are needed. The final checker observes all 424 rows across startup and the prepared windows. Its new row $(0,0)$ is used once in startup, never in the windows and lies outside the entire register graph.

## Physical transfer

The source still uses the [219-operation bounded-hull gate](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/z-native-k-20261128/INTERPRETATION.md). The start of its instruction simulation is a fixed finite calculation. At step 44,189 the new machine is at control 154, head $-121$, with exactly the donor's 186 marked cells. Z219 reaches that same tape and head at step 44,269 with control 155. These labels both represent raw dispatcher 157. The 47-cell address window is the live site `100000`.

Compare the two machines at common source frames. The donor frame invariant retains every unary register and the independent padding. The checks cover each of the following pieces.

* Each of 4,239 dispatches starts with the head at cell 38 of the address window. A jump ends at the prescribed successor, a halt reaches the terminal, and a register instruction reaches cell zero in the specified selector. The literal trajectory stays inside the window until the boundary. The two tables have the same exit head and bits and the same raw control under their respective label maps.
* For a register operation, use the donor's unary-register contract on the common input. The checker follows **both** outgoing rows of every control reachable from the 29 kernel controls, stopping only at a return to the raw dispatcher. This gives 36 controls, 72 transitions and a single possible external target, raw 157. Both literal tables agree with every one of these transitions under their separate maps. A step of either register routine therefore leaves identical tapes and heads, with corresponding controls, whatever the register lengths. This argument covers arbitrarily long runs and padding scans.
* The return comparisons start at cell 1 in raw 117 for an increment, or raw 129 and 117 for the two decrement outcomes. Each ends at the prescribed address with the correct head and bits. There are 2,181 increments, 1,631 decrements, 426 jumps and one halt site. Thus $4239+2181+2\cdot1631=9682$ bounded comparisons cover the dispatches and returns. Every listed successor belongs to the checked site set.

Induction from the common startup configuration now gives the same source computation. No bounded live segment can contain an earlier halt, since the replay reaches its stated boundary and there are no rows at halt. No unbounded register segment can halt, by graph closure. In particular a supplied first halt ends at the checked terminal. This argument uses the same unary-frame invariant as the [Z219 calibration](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/efa-row-bounds-20261129/Z219-Z2-245.md).

## Ordinary numerical result

Write $H_n$ for existence of a blank halting history of the named $n$-state machine. In EFA, an **observed** Z212 halt at time $t$ gives a Z219 halt by time $44269+450t$. After the fixed startup, copy each register step under its label map and substitute the corresponding donor trajectory for each completed bounded dispatch or return. Such a trajectory takes at most 450 steps and replaces a nonempty piece. A prefix ending inside a continuing piece cannot be a first halt. The same construction in the opposite direction has bound $44189+450t$. A bounded rectangular array of configurations of side $O(t+1)$ suffices in either direction, since head displacement is bounded by elapsed time. The finite trajectory choices are fixed and the register comparison is row by row, so bounded induction on the filled array verifies the construction. This transfers the two implications used in the numerical argument.

1. In EFA a supplied $H_{212}$ witness yields an ordinary $Z$-refutation. Use the forward history translation and the [Z219 refutation printer](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/efa-row-bounds-20261129/Z219-Z2-245.md). The printer instantiates Separation with the actual translated matrix in the bounded-hull interpretation. The new history bound preserves its elementary resource estimate.
2. Inside $Z$, use the reverse simulation $H_{219}\to H_{212}$ and the fixed Z219 implication $\neg H_{219}\to\mathrm{Con}(Z)$ to obtain $\neg H_{212}\to\mathrm{Con}(Z)$. This uses the donor's internal proof-to-search construction on its own natural numbers. The arithmetic simulation changes only a finite controller and two fixed launches.

Given a purported $Z$-proof of $BB(212)=\dot b$, EFA simulates through $b$ moves. A halt supplies a refutation by (1). Otherwise EFA prints a $Z$-proof of the surviving prefix by the fixed transition rules. This costs elementary size in $b$. The proposed upper bound and determinism give a $Z$-proof of nonhalting, so (2) gives a $Z$-proof of its own consistency. The [formalized second incompleteness argument](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/December-11-bounds.md#the-two-proof-transformations) converts this proof into a refutation by elementary syntax operations. Either case contradicts $\mathrm{Con}(Z)$ in the stated metatheory, including when the proposed numeral is incorrect.
