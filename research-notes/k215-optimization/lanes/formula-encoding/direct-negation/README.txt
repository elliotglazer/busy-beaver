Direct constant-argument negation, 2026-11-12

Exact arithmetic, unchanged theory and formula codes:
The pinned pairing is P(x,y)=triangle(x+y)+y. Numeric negation is N(A)=4P(A,1).
All source formula macros enter with scratch X=register6 and Y=register7 equal to zero; T=register1 contains A and W=register2 is the formula stack.

Three existing closed source components give an unbounded arithmetic argument:
- node37 loops: decrement T, increment X, continue. It moves all T into X, preserving T+X and every other register; at completion T=0.
- node46 has exact local CFG recorded by the pinned Program.lean. It first transfers T into X while adding T to Y; if X=n>0, it decrements X, adds1 to Y, transfers the remaining n-1 into T, and repeats. Each full round reduces n by1 and adds n to Y. It ends T=X=0 with Y=Y_initial+triangle(T_initial+X_initial)+T_initial = Y_initial+P(X_initial,T_initial). These assertions follow by induction on T for transfer and on n for the outer loop.
- node63 decrements Y and adds4 to T each round. It ends Y=0 with T=T_initial+4*Y_initial.

N20 = serial(node37,CI1,node64), where node64=serial(node46,node63).
Starting T=A,X=Y=0, node37 gives X=A,T=0; CI1 gives T=1; node64 gives T=4P(A,1),X=Y=0. W and all other registers are unchanged. Length20 versus47 for the old F;I push/decode sequence.

N18 = serial(node46,CI7,CI7,node63).
Starting T=A,X=Y=0, node46 gives Y=P(0,A). Two CI7 and node63 give4(P(0,A)+2)=4P(A,1). This uses triangle(A+1)=triangle(A)+A+1. Length18.

The Python macro tests checked100 different A/W inputs for each macro. They supplement the loop-invariant argument; they are not a proof-assistant certificate. No complete arithmetic formalization has been claimed. Known macro entry/exit conditions must be retained by any later implementation proof.

Exact source checks:
All seven explicit F;I occurrences were replaced only in the parsed AX formula forest. The source CFG outside each changed macro maps exactly to the previous source. Re-expanding each new macro to F;I recovers the complete original primitive word and complete original CFG. Therefore the formula/calculus meaning changes only through the separately stated arithmetic macro identity. Both CFG resolvers agree on the changed programs.

Measured results:
N20 all7 occurrences:196 DAG,4174 instructions,depth37,zero6. Source SHA38d0bd29ba7bc7506aae0ec318e8514a4c0100766e1b4e95e96a22c5591ed751.
N18 all7:197 DAG,4160 instructions,depth37,zero6. Source SHA39f3dee368b925cd12b21b117cbf7769a008642d45fbb07ba89b1365ba43a531.
Both allocate217 states with the unchanged root allocator and corrected leaf guards. Full symbolic/runtime checks pass5420 and5399 cases respectively; both canonical startup checks reach the exact pinned frame in58142 steps.
N20 permits coverage-preserving folds1356->213 and1350->1338, giving215 states. Full5420-case and startup replay passes. Folded table SHA49f7323c92922e0b8331f5dbe30c29eb1108000151e86547a371ee3850fa9c87.
The accepted214 alias-unfold method cannot be transferred directly: its required free destination1339 is a real source-decoder role in this new215 table. The transfer script stops at this invariant and produces no candidate.

Exhaustive bounded selective replacement census:
All127 nonempty subsets of the7 occurrences were priced. Replacing all7 is the only196-DAG option; each of126 partial variants costs198 DAG. Retained-role analysis identifies partial variants avoiding the first two negations as46-new-role/129-fixed-role sources. Representative masks4 and124 both allocate218 states, so they were rejected before unnecessary full runtime replay. The best all-replacement215 result does not improve the accepted214 candidate. Further work on this branch is parked.

Artifacts: experiment.py/result.json (N20), experiment18.py/result18.json (N18), allocation20/runtime.json, allocation18/runtime.json, folded20/runtime.json, selective-retention-result.json, and allocation-mask4/allocation-mask124 receipts. Accepted tables remain immutable.
