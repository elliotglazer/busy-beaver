# ZF with a Berkeley cardinal in 450 states

[Binary table](machine.tm) · [Checker](check.py) · [Startup check](ready.py) · [Receipt](receipt.json)

This blank-tape binary machine has 450 working states and 900 transitions. State 0 starts, and only state 156 reading 1 enters the separate halt label 450. The table SHA-256 is 4d4623ea8a3baf60d7fe518d550857bbe566250d71ba005a831e09764be149fa.

Let $B$ be ordinary first-order ZF with Foundation plus a Berkeley cardinal, using the all-coded elementarity sentence of the [451-state argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/efa-row-bounds-20261129/Berkeley.md). No Choice assumption is added. With first-halting-time BB the paper conclusion is

$$
\mathrm{EFA}+\mathrm{Con}(B)\vdash
\forall n\ \neg\mathrm{Prov}_B(\ulcorner BB(450)=\dot n\urcorner).
$$

The dot indicates numeral substitution. The same argument excludes a proof of a numeral upper bound. The finite checks are executable. The unbounded simulation and arithmetic transfer are paper proofs.

## Two changes to the decoder

Start with [James Chang's table](zf-berkeley-451.tm). Keep the old state names during the calculation. On read 0, states 438 and 441 both write 0 and move right to 68. Their former destinations were 87 and 445 respectively. Delete state 445, which has lost its only incoming transition. Lower every higher state number, including the halt label, by one. Every other transition is unchanged up to renaming.

The decoder reads a binary address in a tree of register instructions. State 68 performs the five consecutive formula operations one, imp, imp, one, imp. The old block at 438 performs that sequence three times with internal boundaries splitting the repetitions. The new block uses the subtree at 68 three times by grouping the final two copies together at 441. The following verification compares all instruction successors, since moving a boundary in a tree containing jumps can change control flow.

## Finite simulation

Run **python -B check.py** in this directory with Python 3.10 or newer and assertions enabled. The checker regenerates the new table in memory, compares the literal bytes and verifies the following facts.

1. The old and new tables have identical complete tapes and head positions at the first 774 visits to the dispatcher, state 7. The first visit is at step 39,753. The final one is at step 755,805. It is exactly the donor's [permanent startup frame](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Bootstrap.lean), with slot 107, address 11110001011 and live registers $(0,0,0,0,1,0,0,0,3)$ after the 192 fixed blocks. The donor executes 126 register instructions in this interval. A register selection can visit the dispatcher several times.
2. Each decoder context specifies a control and the preceding two bits. The checker follows each possible scanned bit, permitting access only to these three tape cells. It checks the resulting control, head displacement and every cell against the intended edge. A descending edge preserves all three cells. A return edge can erase one or two designated marks. There are 553 old and 551 new contexts. Each arm takes one, two or three physical steps. The root sees preceding bits 1 then 0. All bits farther away are arbitrary.
3. Starting from the boot state, register entries and jump handlers, following both arms until the dispatcher never encounters the changed states. Thus the donor's [register access](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/RegisterAccess.lean) and return paths are unchanged. During intermediate dispatches, register selection rereads the same complete address, with additional flags on the right. The three-cell check above is independent of those flags.
4. Enumerate all 37,819 leaf addresses in left-to-right order in each tree. Pair leaves with the same index, starting at zero. Exactly 242 addresses change. Each pair has the same instruction, including register number or jump type. Both trees have height 94 and longest zero run seven. The permanent startup address, padded with zeros, selects index 37,736 in both.
5. At each paired leaf, compare every possible next leaf index and change in slot size using the donor's [interpreter](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Interpreter.lean). Both outcomes of every decrement are checked. All 48,596 successor cases agree.

For detail on step 5, the slot measures the distance to the first register, and the gap is the slot minus the decoded address length. A normal increment or positive decrement carries from the last address bit through the trailing ones. An overflow yields a one-bit-longer zero word. The increment keeps the gap, while a positive decrement adds one. A zero decrement cuts through the last zero and carries on the remaining prefix. The same cut after erasing the last one implements the break instruction. For each of these cuts the removed bits return to the gap, and a zero decrement adds one further cell. A restart removes the last marker and, for the deeper restart, the suffix through the preceding one. A fused restart first erases two markers and then cuts through the preceding one. Removed bits return to the gap. In every case the checker decodes the next address with zero padding and checks that no nonzero trailing bit would remain. Slot changes are nonnegative. With at least 107 cells, the gap at a decoded leaf is at least 13, enough for all nine register indices. The address and register-count conditions therefore persist.

At complete instruction boundaries use the invariant that the registers, slot and leaf index agree. The initial comparison establishes it. Each paired instruction makes the same register change and takes the same branch, so the successor comparison preserves it. The donor's [physical interpreter proof](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/InterpreterSound.lean) applies with the checked decoder edges and unchanged register paths. Each instruction takes positive finite time, and an interior step cannot halt. Thus either machine halts exactly when the other does. This is unconditional and allows their physical running times to differ.

## Arithmetic transfer

The comparison is elementary in either direction on a supplied first-halt trace of length $t$. There are at most $t$ complete instructions. In a paired simulation each register changes by at most one per instruction and the slot increases by at most two. Starting from the fixed frame, both tape encodings thus have length $O(t+1)$ at all instruction boundaries. The unary register routine uses at most nine selector passes and a fixed number of scans of these blocks and the address per pass. Each scan advances across the encoded interval or a single block. The total simulated time through the matching instruction is bounded by a fixed multiple of $(t+1)^2$ including startup. Explicit histories and verification of the comparison by bounded induction are available in EFA. The same argument applies within $B$.

Use the 451-state paper result in its two directional forms. In EFA, a supplied 450 halt gives a 451 halt and hence an ordinary $B$ refutation. In $B$, nonhalting at 450 gives nonhalting at 451 and hence $\mathrm{Con}(B)$. Under $\mathrm{Con}(B)$ the first implication rules out a halt. For a purported $B$-proof of $BB(450)=\dot n$, verify the bounded computation through step $n$ and print its elementary $B$ proof. Together with the alleged upper bound, this yields a $B$ proof of nonhalting at 450. Appending the fixed second implication gives a $B$ proof of $\mathrm{Con}(B)$, contrary to formalized second incompleteness as in the 451-state argument.

## Inputs and attribution

The [source table](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/data/zf-berkeley-451.tm) and the [packed decoder graph](decoder.hex) come from James Chang's I0-451 package at commit 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc, under the [included MIT license](LICENSE-Chang). The graph is the hexadecimal digits of decoderGraph from [Tables.lean](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Tables.lean) followed by LF. The 450-state calculation uses the Berkeley proof search in that package. It does not appeal to the package's separate conditional independence statement for $I_0$.
