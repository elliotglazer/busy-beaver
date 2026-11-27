# ZF207 with successful MP's zero push removed

The new table changes only native row `(114,1)` from `(1,R,85)` to
`(1,R,99)`. It retains 207 reachable working states. The deleted source
interval is old ordinals 4302 through 4320, the closed subtree at
`1010101110`. Its following sibling, copy D into T at 4321 through 4327,
moves from prefix `1010101111` to `101010111`. The original CC3 return at
4328 is unchanged. Every AX occurrence of the shared push-and-copy decoder
remains intact.

The full symbolic physical checker passes all 5,619 new source cases,
including 8,640 interior decoder calls. It verifies arbitrary positive gap
and valid register files through the unchanged register engine. The new
literal blank run reaches exactly the old complete frame after 58,616
steps, with the same state, head, and every tape bit. These are source and
startup checks; no new Lean build was run.

## Arbitrary-register suffix proof

Write T for register1, W for register2, D for register4, H for register5,
and S for scratch6. The MP prefix through old ordinal4288 is unchanged.
Its endpoint has T equal to the tested implication code e, D equal to the
candidate consequent d, H equal to the old cache h, and S=0. Scratch7 is
also zero. W is unchanged by that prefix.

The loop at 4289 through4291 transfers T into S. Therefore T=0, S=e.
The comparison at4292 through4301 decrements H and S together. If both
reach zero together it takes the success exit. If one reaches zero first,
its cleanup loop clears the other before the failure exit. Thus both
exits have H=S=0, T=0, and unchanged W,D. The success exit is taken exactly
when e=h. These facts hold for every natural value, including e=h=0.

On success, the new source directly enters the seven-instruction copy at
old4321. Its first loop transfers D into both T and S. Its second loop
transfers S back into D. Since T=S=0 initially, it ends with T=D=d and
S=0, preserving W and H. Failure skips this copy and returns T=0. No
instruction in either branch reads W after the deletion. Therefore the
new command endpoint is exactly

    success: (t,w,d,h) -> (v,w,v,0)
    failure: (t,w,d,h) -> (0,w,v,0)

where v is the old parameter plus the parsed operand, and success tests
the same implication equality as before. The concern that the copy might
add into a nonzero T is excluded by the preceding transfer loop.

The exact graph audit confirms that the only retained edge entering the
deleted interval was old4296 ->4302. It now enters old4321. Every other
retained edge is identical after ordinal renumbering. AX, Shift, parameter
reading, the return, and observation timing are consequently unchanged.
The finite suffix calibration separately tests 10,816 inputs; it is a
check of this proof, not its universal justification.

Root's `review/mp-no-zero-push-compiler.txt` supplies the conventional
proof-word translation. Its added zero under the premises replaces the
deleted automatic zero, while unchanged POP removes it. That argument
must be paired with this exact command endpoint. It does not apply to the
earlier rejected MP-return deletion.

## State-reduction status

The semantic change saves 19 source instructions but currently no literal
state. Native85 remains needed at25 other source prefixes. Removing it
globally would also alter AX construction. Bounded fresh-context folding
and source rotations are recorded separately; no <=206 result follows
from this 207-state table alone.
