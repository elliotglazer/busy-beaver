# A 180-state ordinary Busy Beaver bound for NF + CS and the finite Mahlo scheme

[Machine](machine.tm) · [Replay](verify.py) · [Independent controller comparison](product.py) · [Checked counts](verified.json)

Let $S$ denote pure NF with the axiom that every Cantorian set is strongly Cantorian, without a wellorderability restriction. Let $M$ denote ZFC with a separate axiom asserting the existence of an $n$-Mahlo cardinal for each finite $n$, with order zero meaning inaccessible. Proofs may use different numeral indices. The result concerns this scheme. It supplies no bound here for ZFC with just one fixed order.

For each $T\in\{S,M\}$ the claim for ordinary step-count BB is

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
\forall b\;\neg\operatorname{Prov}_T(\ulcorner\mathrm{BB}(180)=\dot b\urcorner).
$$

The same argument excludes a proof of any numeral upper bound. We use ordinary first-order proofs allowing cuts, interpreted Mac natural numbers for $S$ and finite ordinals for $M$, as in the [earlier numerical argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md). This is a paper proof with finite executable checks. It uses that argument's mathematical inputs, including its typed support and lowering results and its choiceless BF interpretation. No minimality or complete formalization in a proof assistant is claimed.

## Construction

The [December 2 machine](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181) has 181 working states and a SHA-256 digest beginning `6b2980b2` as recorded in the [table audit](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/ordinary-tables-12674.md). We regrouped consecutive pieces of the formula emitter's binary decoding tree. A branch can inspect an earlier address bit and return to its current position before continuing. This allows one state to encode different continuations in distinct contexts. The search used rotations of the tree and changes to such branches, preserving the sequence of 235 emitter tokens. The final proof checks the two literal tables directly.

Apply the 39 [edits](edits.json) to the old numbering. Key $2q+b$ selects the row for state $q$ on bit $b$. Value $4r+2w+d$ writes $w$, goes left for $d=0$ or right for $d=1$, and enters $r$. Graph reachability from 0 then omits exactly working state 138. Remove it and subtract one from each higher label including the halt label.

The result has working states 0 through 179 and separate halt 180. Each [table](machine.tm) row gives state, read bit, written bit, direction and next state. Start at 0 on an all-zero two-way infinite binary tape. There is no incoming edge to 0. Of the two halt transitions only the one from 49 on zero is possible on this input.

## Simulating the two tables in parallel

The [product checker](product.py) uses no source-program analysis. After 11,137 literal moves both heads are at $-7$, the complete sets of 63 marked cells agree, and the control states are the respective roots 180 and 179. Relative to the common head at that instant, the finite window comprises positions $-43,\ldots,8$. The complemented address reads as source path $0001011$ after undoing complementation, followed outward by unused ones. The right guard is $01111100$. The logical register vector is $(1,0,0,0,0,0,3,4,0)$.

Number the 52 window cells from 0 through 51 left to right. The relation at a controller entry consists of a pair of words over those cells, the corresponding head position, and either the pair of roots or the same return scanner in both machines. The exterior tapes are equal and have the unary frame form proved for the original table. Initially the pair of words is identical and the head index is 43. Subsequent return entries use head index 0.

From each such entry, run each controller literally up to halt or the first exit on the left. Every read before that endpoint must stay inside the window. The two outcomes must both be halt or the very same selector. For a selector the leftmost window bit must be one on each side. For the last slot the second bit must also be one. These are the interface conditions of the unary engine. For an increment enqueue the pair of resulting words at the successful scanner 28. For a decrement enqueue both this pair and the pair at the zero scanner 29. Process each distinct entry once.

| Paired check | Count |
|---|---:|
| Distinct entries | 4,128 |
| Increment outcomes | 1,644 |
| Decrement outcomes | 2,482 |
| Halt outcomes | 2 |
| Nonhalting entries with unequal resulting words | 1,167 |
| Longest old finite phase, in moves | 437 |
| Longest new finite phase, in moves | 449 |

The differing words explain why testing for unchanged literal return addresses would be too restrictive. The closure includes even the cases obtained by allowing both outcomes on each decrement independently of the data.

All 56 rows used by the unbounded arithmetic induction coincide. They are both rows of states 1 through 27 and the one-rows of scanners 28 and 29. Use the induction in section 4 of the archive's inherited engine proof. A register of value $v$ has $v+1$ ones and a separator, ordered from the program outward as $(3,2,0,6,5,4,7,1,8)$. The selectors first cross padding and the two-zero gate and then preceding blocks. The copy and return identities extend by induction on each unary length and on the list of remaining blocks. Successful operations shift the gate left one place, adding one padding cell. A zero decrement preserves it. The read-one loops cross all padding back to the window. The engine reads the same exterior on both sides and returns the same outcome after the same number of moves, leaving each controller's own window word in place. Its one-bit interface and any required second bit agree. There is no halt in the engine. The common exterior invariant and the product entry relation therefore hold again.

Induction on the finite phases pairs every actual computation prefix through each completed operation. The boot lengths agree. Each completed finite phase takes between one and 449 moves in either machine, including a terminal phase. All intervening engine segments have equal lengths. Thus a first halt after $t$ moves in either machine yields a first halt in the other within $449(t+1)$ moves. This comparison uses a bound on a supplied history. It imposes no bound on the natural numbers represented by registers in an arbitrary run.

The comparison is elementary in the sense needed in EFA. For a supplied history use bounded induction along its completed phase boundaries, recording the other trace up to the displayed linear bound. The fixed closure is a finite table of implications between 52-bit words. Within an engine segment the identical rows on identical exterior cells couple the traces move by move. Scans and marker identities on occupied subintervals have length parameters bounded by the visited interval of the supplied history plus a fixed frame allowance. Tape arrays at all those times, the phase indices and the checks of the local moves have elementary codes. Consequently, writing $H_k$ for the existence of a written blank first-halting history of the particular $k$-state machine, EFA proves $H_{180}\leftrightarrow H_{181}$. The same elementary argument is available in each chosen object arithmetic.

## Transferring the numerical argument

Use the two inputs at 181 separately. The [trace and full-CS arguments](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#full-cs) and the [finite Mahlo proof transformation](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#the-finite-mahlo-printer) give the following for each indicated $T$.

1. EFA verifies that a supplied $H_{181}$ history yields a $T$-refutation. For $M$ the earlier construction extracts a ground list of elementary size by fixed positive-rank cut reduction on the particular chart derivation, then instantiates a single ZFC lemma and the one axiom of the calculated Mahlo order. No reduction on arbitrary proof ranks in EFA is required. Prepending the bounded history transformation above gives the corresponding implication from $H_{180}$.
2. Inside $T$ there is a fixed proof from $\neg H_{181}$ to ordinary $\mathrm{Con}(T)$. This uses the [lower comparison](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/nf-manuscript-audit-181.md#the-lower-comparison) and, for $S$, the [return to pure NF with CS](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#return-to-pure-nf-with-cs). The reverse history transformation gives $\neg H_{180}\to\neg H_{181}$ inside that same arithmetic. Compose the two proofs.

Given a proposed $T$-proof that $\mathrm{BB}(180)\le \dot b$, EFA simulates this one fixed machine through $b$ moves or first halt. A halt yields a refutation by the first input. Otherwise EFA can print the verification in $T$ of the surviving literal prefix. The proposed upper bound and determinism then give a $T$-proof of $\neg H_{180}$. Append the second fixed proof to obtain a $T$-proof of its own consistency. The formalized second incompleteness argument of the [ordinary bounds](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/ordinary-bounds-12674.md#how-the-proof-obligations-fit-together) excludes this under $\mathrm{Con}(T)$. All proof assembly on the outside is elementary in the proposed proof and $b$. An exact numeral value implies the corresponding upper bound. This reasoning makes no assumption of arithmetic soundness.

## Reproduction

Use Python 3 with assertions enabled. From the [pinned December 2 package](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181), take the verification archive for NF + CS under the verification directory. Its SHA-256 is `5779f6ba8cd76760fb54d363577d2400c52902a1e174cccb53e4c447fdf410a4`. The new table has SHA-256 `26dcefa1d62cf54707080fb1d6fb7e28e45f55aa7726e6a1a0a33b7109fc9a35`. Preserve the table's LF bytes.

```sh
python -B verify.py /path/to/NF_CS_181_Verification_2026-12-02.zip
```

The [replay script](verify.py) checks the archive digest before extracting or running any code. It reconstructs the exact table, compares the controllers, then gives a disposable copy of the original checker the new table, compacted state map and updated seed identification. It changes no verifier program. The original source binding, arithmetic identities and full controller checks run again. The 80-instruction join still reaches source PC 0 with registers $(6,0,0,0,0,0,0,0,2)$. The source-sensitive closure covers 4,325 phases, 2,983 distinct issued words paired with source instructions, two extra zero decrements and one halt. Its count differs from the controller product because it tracks source instructions and proven zero information. The output is compared with the [saved receipt](verified.json).

The source binding and the mathematical comparisons have the scope of the original [finite Mahlo review](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/finite-mahlo-181-review.md) and [manuscript audit](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/nf-manuscript-audit-181.md). The inherited arithmetic engine's [license](LICENSE.ZF_ENGINE.txt) is included.

