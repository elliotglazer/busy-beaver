# Search records for the 187-state machine

The native compiler reused two existing instruction sequences. The resulting 188-state table had a spare zero arm. Reassigning the startup action to this arm produced the 187-state table. A separate CaDiCaL assignment on the sparse native roles produced the identical SHA-256 digest. The published verifier one directory up regenerates the machine and tests it directly.

The native188 files record the fixed-layout SAT instance, model, role map and count comparison. The 186-state instance contains an empty clause after compatibility propagation. This bound concerns only the specified role assignment problem. Other layouts and changes to the decoder are outside that bound. The native replay receipt includes the captured SHA and window, kernel and startup checks.

The diagnostics file records counterexamples in a different search over transition rewrites. Two smaller candidate tables loop from the blank tape; another gets through startup and loops at a required decoder window. In each case a period-four return to the same control, head and tape rules out that candidate. These failed candidates do not change the 187-state record.
