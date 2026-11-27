# EFA1921: bounded codeword experiment

Date: 2026-11-27. Author: EFA lane. Status: exact literal table reproduced, complete semantic/physical checks passed, author paper transfer below. This new packet is not yet independently reviewed or published. All EFA1922 files and earlier freezes remain unchanged.

## Exact result

The table efa1921.tm has SHA-256 288394d963bf0c2a97dd4cfac83e37a998b7197aef2067de5d9e5fda35254fbb, 1921 working controls, start 0, terminal 1921, symbols 0 and 1, and an all-zero two-way initial tape with head at 0. Its map is acbf378028a382af352c2ce55e6e2d0aedae5e33f94b29cdfc55191e2a60bd4a. The independently reconstructed covered-row mask is 21f9ff501945233d2dd672d7c9cca3cf65b441a1928cc96a55aa39af875f24df.

The ordinary EFA1 specification is unchanged, exact physical-file hash 68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf. The source proof and full arbitrary-input implementation proof are the frozen EFA1922 manuscript 88445ac8fe3c074ca3bd5842a59e5ca6365239599c18c15b5ed6fee413411174, which includes the direct ordinary proof conversion from the EFA9840 baseline. Its 60-file manifest is a4b9e4e176fd844c20ee66209861deb3672fb4781fec3d5680aeeaaed1fa159c.

## Local semantic proof

Swap the leaves E and Q below the internal codeword prefix 1000. Old E=10001 becomes 10000; old Q=10000 becomes 10001. All other eleven codewords are unchanged. Both have length five. Every raw unary operand following C is unchanged. The same reoriented tree is used for the execution and skipping decoders. At every codeword boundary the leaf operation and its raw operand agree with the corresponding old stream. Literal phrases therefore execute the same pushes, Q compares the same goal, E takes the same dispatch, and the parameter-pool routine restores all fields identically. Relate cursors by their offsets into the corresponding fixed streams. Corresponding data stacks and pending proof annotations are equal. Copying and clearing the ROM/cursor preserve this relation, though the coded bit strings differ. Induction over consumed codewords proves equality of trial verdicts for every finite candidate.

This transformation also applies to the 40-bit initialization record. Its primitive expansion is still exactly the reversed 23 goal bits followed by G,E. Its final codeword changes from old E to new E. No parsing or comparison instruction is introduced. The reset still copies counter to candidate input and executes initialization. Each subsequent nonempty dispatch skips the initialization exactly once before reading a candidate selector. The bootstrap does not become a selectable clause or an accepting proof node. Failed partial operations are cleared by the unchanged reset. Thus the ordinary 61-clause certificate language is exactly preserved, including unused trailing input and all malformed-candidate termination behavior.

The verifier remains 121 instructions, eleven stacks and 7252 ROM bits. Every record length is unchanged. This is not a new consistency encoding or a claim of a control-state isomorphism.

## Literal realization

The raw engine is unchanged in size at 1065 controls. The dense width-eight printer now has 1176 controls and the converter 100, giving 2341 raw controls. The six-zero marker, 7268 packed bits, 909 blocks, four padding zeros and 852665 printer steps are unchanged. A byte-array run and a separate signed-coordinate simulation both reach the canonical 7264-symbol file after B=106149059 transitions, at head -7277, with the same zero guard, blank right exterior and 911 permitted exterior ones. The signed-coordinate run checks the literal map equation at every transition. Two boot moves then reach the canonical instruction entry.

The universal body coverage checks all 15488 emissions, 237 feasible returns and 816 core windows. The exact row union has 3922 rows: 2209 startup/boot, 842 emission, 478 return and 393 core. All 1921 working images occur, with one halt route. The map preserves write, direction and next-state image on every marked row and maps every covered working state to a working state. The arbitrary-file phase argument from EFA1922 places every reached row in this union. Therefore induction on physical steps identifies complete tapes and heads, and an alleged literal halt cannot arise at an image of a working raw state.

The full glue check also covers 363 broad outcome choices, 596 graft equations and 1408 binary windows; three corruptions are rejected. A deliberately changed first literal write is also rejected. The two fold orders give 1930 and 1921 controls. Their finite generation is not a proof of global minimality.

## Exact EFA-internal endpoint

Use the frozen EFA1922 full-history convention with only the working and terminal tests changed to 1921. For duration t, print 1^ell 0 followed by ell-bit binary t+1, ell=floor(log2(t+1))+1, then t+1 complete rows. Each row has all 2t+1 tape bits on [-t,t], a one-hot head marker of length 2t+1, and twelve control bits. Row width is 4t+14. A bit word w is encoded as 2^|w|+value_2(w), MSB first. All adjacent literal transitions and the initial and terminal tests are checked. The history code is below 2^{20(t+2)^2}; it contains all intermediate rows.

All source bounds are retained with R=7252, N=121 and K=366:
M(L)=32(R+K+100)(L+2)^2;
T(L)=100(N+1)^2(R+1)(L+4)(M(L)+3);
U(L)=100(M(L)+40)(T(L)+1).
Replace only the cold-start constant by B=106149059, giving t(L)=B+2+2^{L+1}U(L). The elementary ordinary-proof-to-script conversion, finite prefix-code relation and literal row simulation compose in EFA. Their bounded invariants require no cut elimination or truth predicate.

For reverse extraction expand the fixed cold start, two boot moves and at most t+1 positive-duration VM instructions, with literal duration bounded by D(t)=106149059+2+100(t+2)(7264+t+40). The file has at most 7264+t+1 symbols. Deterministic configuration comparison with a supplied rectangle forces actual acceptance if that rectangle halts. The unchanged pending-child annotations recover an ordinary EFA1 refutation through the frozen source conversion. Hence the inherited argument proves in EFA1 that absence of this exact full history is equivalent to ordinary Con(EFA1). This is an author paper transfer, not a new Lean theorem; independent review is pending.

## Bounded experiment and reproduction

The experiment sampled exactly 128 of the 4096 orientations of the thirteen-leaf tree, including orientation zero, each single swap and its complement, then a deterministic xorshift sample with seed 0x6efa1922. It priced widths 7,8,9 (384 raw constructions), and replayed/folded the eight smallest raw choices, which already included the unchanged baseline. Baseline orientation zero, width eight reproduced 1922. Six sampled choices reached 1921. No further search is planned in this packet.

Run node rebuild.mjs for the exact winner, node semantic.mjs, node independent.mjs, and node verify-corruptions.mjs. node search.mjs repeats the whole stated bounded sample. The semantic replay passed 366 record cases, 732 malformed rejections, 180 pool cases, 24 tree cases, 30 reset cases, 20 bootstrap cases, ten ordinary-EFA proof fixtures with wrong-goal/truncation controls, and a nullary toy. The physical replay covers 106149059 startup transitions plus all phase windows. The finite evidence binds the concrete implementation; the all-input codeword relation and inherited bounded invariants supply the general theorem. All source and agent notes are included. Copied backend proof templates remain donor references; this note states the actual EFA1921 claim.
