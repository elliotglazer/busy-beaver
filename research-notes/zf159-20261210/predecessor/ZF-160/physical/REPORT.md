# Physical review of the earlier 160-state machine

AI review, 6 December 2026 UTC. **I accept the reduction from blank to the edited 2,418-site program** for [pop1.tm](../pop1.tm), SHA-256 `13f2de26780a86ad23ac859f2c526cfef92f66044313114476b1008b5ec8cc19`. I found no discrepancy on the required domain. Two positive branches genuinely leave the address set, but neither can be taken from the seed. The edited blocks change the computed term, as intended. The logical justification of that edit is separate.

I reconstructed the expected graph from Elm and the 184-letter [target](../target.txt), separately from the original extraction. I adapted my preceding physical audit, with new tests for the shorter program and its constants. Run from this directory to reproduce the log (`run.log`).

    python3 -Bu challenge.py

Audit (`audit.py`) builds the program and derives the windows. Challenge (`challenge.py`) also decodes the literal back to instructions, checks edited blocks and guards, and runs zero tests (`zeros.py`) on the whole graph. No production extraction routine is imported. The log pins inputs. This copy compares the regenerated data to two included files without overwriting them. Their hashes are

| File | SHA-256 |
|---|---|
| expected.json (`expected.json`) | `cd3f3ece5a09204c582858be8d925f37da6eb9f0a0af58b2d357e84f20c5364d` |
| windows.txt (`windows.txt`) | `62be25a2fd78ea60ee3a3f36ca31a05b5fb5aa32e1cfd34757dcac6a0be76917` |

After completing the independent runs I compared the regenerated graph and windows with [the initial program](../pop1-program.json) and [word list](../pop1-W.txt). Both files agree byte for byte. Repeat with `cmp expected.json ../pop1-program.json && cmp windows.txt ../pop1-W.txt`.

## Literal, seed and expected graph

Compact the active rows of hunt-161-111.txt (`hunt-161-111.txt`) with sparse 45 first, then increasing order. This reproduces the literal byte for byte. There are 160 working rows with binary writes, unit moves and in-range labels. The only missing arm is printed 103 on zero. Sparse root 106 prints as 90. I also parsed the annotated binary tree with the historical letter names and obtained the target. The physical proof uses direct transitions throughout.

Begin in printed 0 at physical 0 on an all-zero two-sided tape. After **10,200 defined moves**, state 90 scans physical −8. I checked the complete support against Elm after 10,312 moves. Put cell 0 at physical −47. This gives the same seed, site 18, head at 39. Cells 0 through 48 read 39 ones, two zeros, six ones and two zeros. The right exterior is blank. To the left, read eleven pad ones, two zeros, then registers (4,0,2,6,0,0,0,0,0) in that order. Each is a run of one more one than the value followed by zero. The remaining tape is blank.

The pinned Elm spelling is also the first line of Chime’s input. Replacing the two occurrences of `ddI++` at offsets 34 and 180 by `P++` exactly yields the initial target, with no other edit. All offsets here start at zero. I normalized every ordinary letter expansion in Elm's sites 37 through 2376 to local branch targets. All occurrences agree per letter. For P I used the common ten-instruction push at the beginning of a, d and h, omitting their final register copy. Its semantics is proved below.

Each edit reduces 51 sites to 12. The new blocks start at 529 and 2268. The fixed prefix still has 37 sites and the fixed continuation starts at 2299. I relocated every destination in those two fixed parts. Their only target inside the replaced body is its first site 37. The other targets are either before it, unspecified, or in the continuation and decrease by 78 in the last case. Thus there is no stale destination into a deleted block.

## Why P++ pushes 2

Number a block locally from 0 to 11. Let the incoming values of registers 1, 2, 3 and 8 be y, t, w and s, respectively Y, T, W and S in the usual notation. Put u = w+s. The following calculation even allows dirty scratch.

* Sites 0 and 1 empty W into S. Sites 2 through 4 move S into Y, increasing T once per transfer and once more. At 5, Y is y+u, T is t+u+1 and W and S are zero.
* Starting at 5 with T equal to n and S zero, sites 5 and 6 transfer n to S. At 7, zero exits to 8. Otherwise one unit is removed and sites 3, 4 and 2 transfer the remaining n−1 units to Y and T, returning to 5 with T equal to n−1. This proves termination by descent. The total extra contribution to Y is the triangular number at t+u.
* Sites 8 and 9 empty Y into W. Sites 10 and 11 increase T twice. The result is T = 2, W = y+u+tri(t+u), Y = S = 0, all other registers unchanged.

On entry with Y = S = 0 this is precisely W = C(t,w), T = 2 for C(i,j) = tri(i+j)+j. The pair stores the old top above the previous stack.

The entry condition deserves care. The first site of either block is also an internal loop target and can then have S positive. Check **external** entry only. For the first block, the interval 523 through 528 can be entered only from 522 on S zero. It preserves S and exits to 529 only after 527 takes Y zero and 528 increments T. For the second, sites 2263 through 2267 have only the external incoming edge from 2262 on S zero. They preserve S and exit to 2268 on Y zero. These are the only outside edges into either entire edited block. Neither interval contains the seed. No cleanliness assumption about an earlier command is needed here.

As a negative control, on all-zero inputs Elm’s former blocks both return T = 6. Direct identification with that term fails. The script checks the new formula on 256 input quadruples per block and crosses each whole block on three actual tapes including dirty scratch, comparing the full output and pad.

## Arithmetic for arbitrary finite registers

The script checks every printed arm used here. This is the same unbounded arithmetic as in an earlier arithmetic argument, reproduced below. In increasing cell order the file immediately before the pad has form

    A 0 1^m B 00

where m is the selected register value plus one. A and B consist of blocks `0 1^k` with positive k. B contains the j lower numbered registers. Starting on the mandatory one at cell 0, selectors 9+j and 19+j cross ones leftward and count j+2 zeros. They enter 45 for addition and 3 for subtraction on the selected run’s rightmost one.

Let `[q]` precede the symbol read in state q. For S any concatenation of pieces `1` and `01`, the following sweeps hold.

    0 [6] S 00    →    S 00 1 [28]
      [7] S 00    →    S 00   [29]

For either first piece X, rows 2 through 7 send `0 [6] X` to `X 0 [6]` and `[7] X` to `X [7]`. At the final two zeros direct substitution gives the displayed exits. Induct on the pieces.

Subtraction steps left in 4. When m = 1 it sees zero and sends 7 onto the last one. The second sweep leaves file and pad unchanged. Otherwise it erases a one and sends 6 onto the last one. Apply the first sweep with S equal to `1 B`. The run loses one and the pad gains one.

Addition scans left in 45 across the selected run, changes its delimiter to one and enters 2 to the left. On each earlier block, 2 erases its last one and 45 turns its delimiter to one. The resulting transformed list T replaces every `0 1^k` of A by `1^k 0`, giving `0 T = A 0`. On the exterior blank 2 writes one and 4 erases the first symbol of `T 1^(m+1) B`. It was one, including when A was empty. Its tail S still decomposes into allowed pieces. State 6 scans that tail. The first sweep shifts S left and appends one pad one. Together with the exterior one just written, this restores `T 1^(m+1) B` farther left. Including the next blank as initial delimiter yields exactly the desired file by `0 T = A 0`.

Both returns scan the original pad, possibly empty, then cell 0. The one loops of 28 and 29 deliver that state at cell 1 with the whole window unchanged. The loops and sweeps terminate for any finite file and pad.

## Exact finite closure

I assigned windows by propagation from the seed, requiring full agreement at every repeated destination. Only the excursion proved above is replaced. A call must reach cell 0 on one in the correct selector and occur exactly once for arithmetic and never for a jump or stop. All ordinary window reads lie between 1 and 47. Each continuation must give the complete target window on its first return to 90 with head at 39. The resulting 2,418 windows are distinct. Line i of windows.txt, counting from zero, complements the cells from 39 down to 0 for site i. Cells 40 through 48 are always `011111100` at dispatch.

There are 1,347 additions, 1,062 zero returns, 1,060 specified positive returns and eight jumps. These 3,477 continuations take from 28 to 159 defined window moves each, excluding the arithmetic excursion. Site 7 reaches the missing arm at cell 37 on its third attempted step. The finite cases touch 297 state-symbol pairs including the stop, and startup adds the other 23. This coverage gives no lower bound.

I checked every case twice on full literal tapes, with pad zero and pad 23 and different register patterns. Separately I used an integer window decoder to follow the first physical selector before choosing any return, then followed every applicable return and looked up its output by the complete window. This readback exactly reproduces expected.json, including both missing destinations.

## Which branches are restricted

On real tapes with register 7 equal to one, all other registers zero and pad zero, sites 6 and 2308 return after 168 and 180 moves respectively to state 90 at cell 39 with **no valid site word**. These are the only two unspecified positive outcomes. Neither site is the seed. Each has just the immediate predecessor's zero return on register 7 as an incoming specified edge and retests that register. A first departure by either edge is impossible.

Two more inherited jump replacements have the same guard, with valid positive destinations that are nevertheless unreachable. Here is the full mapping.

| Donor | Pop | Positive destination |
|---:|---:|---:|
| 9 | 6 | absent |
| 2425 | 2308 | absent |
| 2440 | 2320 | 2367 |
| 2496 | 2373 | 2399 |

The comparison starting at 2299 has only one external entry, the Y zero edge of 2298. Its preceding loop was entered on S zero at 2293 and preserves S. At 2299 through 2301, A drains into Y and S. Site 2309 can be reached only after that drain, with A still zero. In particular its positive destination 2312 is unnecessary. Comparing H to S consumes both counters and clears any surplus by the drain loops. On equality exit via 2309, D and Y survive. On inequality D moves to H and Y to S, then the same consumption and draining implement the second comparison. Transfers terminate by descent. Counting each successful unit decrement and increment gives the following for entry values A=a, D=d, H=h.

* When a=h, exit at 2321 with Y=a and D=d, adding 4a+h to the pad.
* Otherwise exit at 2321 for a=d and 2374 for a different d, with Y=D=0, adding 7a+h+3d.

In either case A, H and S end zero and unrelated registers are untouched. I checked all 17,576 triples with components below 26. A separate finite analysis tracks zero versus positive per register, allowing either sign after a positive decrement. Its 264,077 reachable site-pattern pairs overapproximate actual reachability and confirm the five impossible positives above.

Induction on completed dispatches now pairs the blank machine with the edited graph on site, registers and pad. Every continuing dispatch takes positive finite time. Only the specified stop can end the run. This gives both directions of halting equivalence. The argument is written with executable finite checks. I did not verify the logical adequacy of the new constant, produce a kernel proof or derive an independence bound in this review.
