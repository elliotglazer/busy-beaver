# The literal binary machine

Use the integer line, every cell zero, state 0, head at 0. Read [machine.tm](machine.tm) as source, input, output, direction, destination. All 133 working labels from 0 to 132 occur in the reachable directed graph. State 44 on zero writes zero, moves left and enters halt 133, the only halting transition. Count that move. The 266 actions are pinned both by the text file digest and by the numeral in [Literal.lean](lean/Literal.lean). Field 2q+b of ten bits has value 4 times the destination plus the output bit plus two for a rightward move.

## Construction and blank prefix

The coded control word reuses the formula fragment `ZC*+` to form a header. It runs once at entry to the axiom loop. Rank repetitions go directly to the cache increment. This distinction is needed for soundness. All arguments below use the final table alone.

The [kernel startup](lean/Startup.lean) and [origin](lean/Origin.lean) prove that at step 311720 the state is 128 and the two rays have the values of the following tape, translated to head −10. [dense133.py](dense133.py) independently checks the absolute coordinate. The control word occupies cells −49 through 0. Its cells −10 down to −49, in that order, are the complements of the bits of 3158 with the low bit first. The head is on the low bit. Cells −9 through 0 read from left to right are 1000101011. A further 001 lies to the right. Going left from the left edge there are 345 ones, two zeros, then seven blocks encoding O,T,R,B,C,L,S with values 49,0,9,0,30,0,0. A block for v is v+1 ones and one zero. There is no eighth block. All remaining tape is blank. No assumption on behavior before these 311720 steps is necessary besides the literal finite check. The later direct cut at step 430128 is at the same head and state with address 598, 443 padding ones, registers 0,0,9,0,30,0,49 and still no W. It checks an additional 99 requests and the transfer in [Transfer.lean](lean/Transfer.lean).

## Unbounded file contract

Use zero-based slot j. At offset −1, state 8+j requests increment, state 17+j requests test-and-decrement. The 18 states 7 through 24 skip ones leftwards. On zero they step left reducing the state by one, except 7 goes to 47 and 16 to 3. The file operations start by passing the arbitrary padding ones, two gate zeros and j preceding blocks. This puts state 47 or 3 on the first one of the selected block. Here are ten exact identities in physical left-to-right order with zero-based indices. A row specifies start state, index, local word, end state, index, word, duration. All reads are inside the given word.

    47 0 0     2 -1 1     1
     2 0 11   47 -1 01    1
     6 0 00   26  2 00    2
     6 0 01    6  1 01    3
     3 1 01    6  2 01    3
     3 1 11    5  2 10    7
     2 1 001   5  3 010   2
     5 1 01    5  2 10    5
     5 1 001   5  3 010   4
     5 1 0001 25  3 0011  4

State 5 has a zero marker immediately behind it. The last three identities carry this past an ordinary one, a separator with a compulsory one, and the final gate with cap one respectively. Induction gives passage across all preceding blocks, preserving them and adding one to padding. State 6 returns unchanged through these blocks and the gate using identities four and three and rightward one scans. Identities five and six initiate these returns for a zero and positive decrement, respectively, giving the correct new value.

For increment, state 47 scans the selected ones left, turns their separator into one and enters state 2. Let D be the remaining blocks farther left in physical order, each a zero followed by a positive number of ones. The suffix transformation is 00 D 1 → D 010, from state 2 just left of the last one to state 5 just past the result. The initial blanks are available beyond the file. The empty case is identity seven. If D ends in a zero and v+1 ones, identity two, v one scans and identity one yield 00 D' 1 1^v 0 1, in the right position to apply the induction hypothesis to 00 D' 1. Then carry the marker through v ones and the separator-plus-one. This gives the claimed transformation. For the selected block this supplies its new separator, an extra one and the marker. Carry the marker through its old ones and all preceding blocks and return at the gate. This proves increment with a blank left exterior. All inductions have finite length even for unbounded values.

Successful operations return in 25, a failed test in 26. Return through the old padding by the one scans of these states. The head is again on offset 0 with the entire window unchanged. The outgoing and incoming scans through arbitrary additional padding terminate. Offset 0 is the mandatory cap one. Unary.engine_progress in Progress.lean proves this complete contract with positive duration, for arbitrary unary values and arbitrary finite exterior, on the very same Boot.run rays. Unary.simulation proves the general time coverage lemma.

In the last identity the source states are 5, 32, 31 and 28, giving four moves. The durations in the independent check are 1,1,2,3,3,7,2,5,4,4. See [Progress.lean](lean/Progress.lean) for the unbounded induction. The controller accounts for the effect of a failed test on the following scan.

Until the first W request only O through S are used. At that W test S=s is positive. After passing its separator, 3 finds a blank, 26 changes the separator to a one, and 27 turns the outermost S one into a zero. Thus 1^(s+1) 0 and exterior zeros become 1^s 0 1 0 and exterior zeros in order away from the cap. State 25 returns through the file and gate, giving the **success** branch, new values S=s−1, W=0 and otherwise intact data. In particular the missing slot behaves as a virtual W=1 only after subtracting one from S. [Install.lean](lean/Install.lean) proves this for arbitrary preceding values. The arithmetic consequence and the necessary positivity proof are in [dynamics.md](dynamics.md).

## Controller closure

Use the PC numbers of dense133.py. In the formal image [labels.json](labels.json) supplies the dense numbering. Start at PC2009, dense 1470, allowing positive O,R,C at the blank cut. Treat the absent W as zero for the initial path. Propagate possibly positive registers by union, adding each incremented slot, retaining possible positivity after decrement success and deleting the tested slot after failure. Suppress success on guaranteed zero. After issuing an arithmetic instruction take its postcondition into the next scan, then reopen to the reusable mask at the next issued instruction. An extra decrement of a known zero is allowed if its failure continues that same phase. The actual extra tests use only O and L, so they do not interact with the missing block.

From the cut and every success and failure input, literal simulation through the 50-cell control word reaches the expected selector and next issued word or the specified halt. The head never accesses the exterior suffix during these scans. There are 1516 nonhalting arithmetic sites with one issued word each, 2231 phases, 2251 selector exits, 21 extra failures, one halt and at most 266 in-window steps per phase. All controller paths and the branch obligations for these inductive masks are finite. [Physical.lean](lean/Physical.lean) combines them with the quantified file induction and the initial seven-block path. [Correspondence.lean](lean/Correspondence.lean) ties this result directly to the packed iteration.

The observer addresses have changed. The phase audit (`phases.txt`) uses whole address numbers. The failed C test at 22 now leads directly to the first observer C test at 78. A success gives L− at 2254, a forced failure, then C− at 1102. Another success gives O− at 3278, a forced failure, then C− at 590. Failure precisely here halts. Earlier failures or a third success lead directly or via the forced O− at 462 to 46, where C is cleared. Then 158 begins unpairing S. Both L and O are zero throughout observation. This proves exact detection of two. The positive tag path reaches the first rank test at 86. A success there calls the new header, beginning with S− at 2134. A positive result on the repeated rank test at 214 instead gives C+ at 726. Failure of either test starts MODE with S− at 2102. The comparison and reset are justified in [dynamics.md](dynamics.md).

Each file operation and each internal phase takes positive finite time. The command argument proves the unbounded programs advance through finite command segments or halt. Conversely, a packed first hit produces a finite literal halt by concatenation. This rules out a stall inside the simulation as well as a false halt at a controller boundary.
