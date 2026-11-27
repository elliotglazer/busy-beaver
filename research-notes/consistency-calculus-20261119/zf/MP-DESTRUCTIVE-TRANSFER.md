# Destructive MP transfer costs one extra decoder state

Starting from the validated no-zero-push207 variant, replace the restoring
copy D into T with the closed loop CD4; CI1; CC2. The comparison leaves
T=0 and scratch6=0 on the success branch. Each loop iteration decreases D
by one and increases T by one; T+D is invariant. It terminates with D=0
and T equal to the original D. It does not touch W or any scratch register.
Thus successful MP returns (b,w,0,0), while failed MP remains (0,w,b,0).
AX, Shift and observation timing retain their previous source edges.

The new source has 4,318 instructions but its directly assembled table has
208 reachable working states. The restoring copy remains needed elsewhere
in AX. Its replacement needs the decoder pair `(0,R,112)/(1,R,53)`, where
native112 is CD4 and native53 decodes CI1/CC2. No existing state has that
pair. None of all207 existing target states implements all four complete
symbolic contracts of the new three-instruction loop at its new address.

The explicit208-state table passes all5,614 complete symbolic source
cases, including8,632 interior decoder calls, and reaches the exact old
blank-start frame after58,616 steps. The source graph audit confirms that
only entry4296 enters the replaced interval. Every external source edge
is unchanged after ordinal renumbering. Another10,816 finite suffix
calibrations agree with the arbitrary-register loop argument above.

To avoid the new state, the bounded contextual search examined all four
existing decoder states sharing one of its rows. It tried3,328 helper
actions against10,809 complete decoder contexts, including startup and
interior calls. None passes. This excludes that local merge family, not
every possible implementation of the destructive command.

The result is a measured cost regression, not progress toward <=206. No
kernel build was run, and the proof-word translation for this further
command change has not been independently reviewed here. The retained
smaller alternative remains no-zero-push207.
