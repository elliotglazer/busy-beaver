# Direct comparison of KP338 and KP350

The two raw register programs are isomorphic by lexicographic rank of the
instruction addresses. Of the 7,152 addresses, 5,919 change. The isomorphism
preserves the operation, register index and all 9,832 ordered successor
entries. Both blank startups reach the same frame at address `100000` after
44,269 moves. Each program assigns a distinct 47-bit window to every address.
The two sets of seven graft prefixes are disjoint. The arithmetic gate and
four logical heads agree exactly with the independent reconstruction in
`calibration/check_source.py`.

This gives a direct way to apply the
[KP350 calibration](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/machines/kp350/calibration/THEOREM.md).
At register boundaries relate configurations by the address bijection and
equality of all registers. For an increment or decrement, the windows route
to the same register selector. The unchanged kernel gives the same update
and test result, and the return windows give corresponding addresses.
Jumps and halt are checked directly. This is a correspondence of register
events. The two decoder layouts may use different numbers of tape moves.
The separate quotient in each version preserves each covered tape move.

For the forward implication EFA uses finite lookup at each completed event
of the supplied KP338 history, with KP350's bounded lookahead for a final
incomplete command. The same proof reader yields a KP refutation. For the
converse KP carries out the old proof compiler with its arbitrary retained
store, the leading PUSH, and the final halting Shift. The resulting
enumeration reaches halt by the same register induction. Thus the fixed
internal implication from nonhalting to consistency still holds. No bound
on proof search is used in EFA. Given a claimed numeral upper bound, EFA
under consistency prints a KP proof of the concrete surviving prefix, combines
it with the upper bound to prove nonhalting in KP, and then applies the
same syntactic second-incompleteness argument. This covers equalities too.
The unbounded reasoning is a paper argument.

## Additional finite check

Run the [comparison](compare.py) with assertions enabled. The first argument is the original physical directory and the second is the directory containing this note.

    python -I -B compare.py REPO/machines/kp350/physical .
