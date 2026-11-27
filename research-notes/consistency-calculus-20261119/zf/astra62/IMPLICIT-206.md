# AX with a trailing MP operand

The source and literal hashes in ax-implicit-mp-receipt.json bind a 4,335-instruction program to a 206-state table. The arbitrary-register checker passed 5,637 source/branch cases with 8,670 instruction-interior decoder entries and no changes to the protected register-engine rows. Blank execution halts after 44,441 transitions. This rejects the table as a consistency machine.

## Command endpoints from a valid frame

Write dec(W)=(first(W),rest(W)), with dec(0)=(0,0). Let an AX command read a fourth field z after its usual operands. Its final Push saves its gate G above the old AX stack V, and clears T. Instead of the old break, it enters the ordinary MP reader on T=H=D=0, W=pair(G,V). That reader tests impCode(0,z)=0, which holds precisely at z=0. The successful transfer moves zero to H, whereas the failure path leaves H=0 and D=z. Either path takes Shift, observes zero, and pops G. Thus AX returns (0,V,z,G) for all z. The selected compiler uses z=0.

Explicit MP(x) sets v=D+x. On failure the added Shift takes (0,W,v,0) to (0,rest(W),v,first(W)). On success the closed three-instruction donor moves D to H, thereby setting D=0. Shift observes v=1 immediately. Otherwise it returns (v,rest(W),0,first(W)). Explicit Shift is unchanged.

## Compilation with arbitrary underlying stack

Use AX with fourth field zero. After its first two explicit Shifts the old and new AX executions agree. The first Shift never observes 1 because a gate has residue 0 modulo 4. The second observation sums a gate and the first head, both of residue 0. All later steps therefore have the pinned scaffold endpoints. In particular POP = AX(0,0,0,0); Shift^10 preserves top and takes (t,W,d,h) to (t,rest(W),0,first(W)).

Let C = AX(0,0,0,0); POP^9. The constructed stack is the eight heads followed by saved top t and then W. Its producer sets T=0. Nine POPs return (0,W,0,t) on arbitrary registers. Consequently C;C is an unconditional DISCARD. AX(0,0,0,0); POP^8; C is an unconditional PUSH, returning (0,pair(t,W),0,0). These operations avoid an assumption about administrative MP failure preserving the stack.

From (0,W,0,0), J(u) for u>0 executes PUSH;MP(u). The MP test fails because impCode(0,u)>0; it consumes the padded zero, leaving (0,W,u,0). J(0) is empty. The pinned GEN uses PUSH, J, Shift and AX followed by nine Shifts, so its proof transfers to these macros. The head and rho suppliers use the corresponding scaffold identities. For the gate use DISCARD; AX(a,d,h,0); Shift; POP^8. The Shift exposes G, and the eight POPs remove heads 2 through 8 and the saved zero, restoring the arbitrary base stack.

To compile MP, first discard the old top and push zero padding without changing the underlying W. Compile the implication over this padded stack and PUSH it, compile its antecedent over the larger stack and PUSH it. Two Shifts place the antecedent in T and the implication in H, or observe a contradiction already. Then MP(b) observes b=1 immediately or leaves (b,W,0,0) because it consumes the zero padding. The derivation induction allows earlier halting. Appending Shift observes a compiled refutation that has finished with T=1. Starting with the unconditional AX-first PUSH gives a single uniformly halting word over arbitrary input store.

For soundness every saved theorem, gate and logical head has the same proof justification as in the pinned calculus. Successful MP justifies v. Failed MP and Shift only move or clear justified values. A sum of two justified codes equal to one includes a justified 1. This proof applies from valid sound stores; the blank bootstrap never reaches the necessary counter frame.

The natural inverse encoder inserts pair(z,tail) at AX's previous tail position: tag pair(a+2,pair(y,pair(x,pair(z,tail)))). All recursive tail reads decrease under the pinned positive-cursor convention. Taking z=0 realizes the compiler choices. Appending arbitrary fields after a halting prefix produces unbounded indices since Cantor pairing dominates its second argument. The resulting fairness argument works from any specified finite counter, provided the modified fetch contract and valid initial frame hold. No new kernel endpoint is claimed.

## Cold-state measurements

All 206 initial working states on blank tape were checked through 150,000 transitions, allowing an arbitrary theorem store in a cursor-zero scheduler frame. None reached such a frame. The first failed alarm on the specified start occurs at pc10 with counter 1, T=1 and all remaining registers zero. Its gap is 45. Source strength alone cannot fix this.

The cold boot supplies a bit absent in every warm entrance to row (99,1). At tick 38 the addressed triple starts 110; every warm entrance starts 100. A native scanner reached by changing this row can inspect the next cell. The 206-state cold-right variant retains all 5,637 cases and 8,670 interior entries but still halts, at 44,447. The cold-selector variant also passes the full check. Its exact configuration (state 3, head -4, marked cells {-3,1,3,4}) repeats at ticks 22 and 54. Determinism proves permanent nonhalting of that variant in elementary arithmetic. ZF therefore cannot prove the target equivalence for this variant assuming ZF consistent.

The full-engine one-row screening included the non-oracle register engine, with local rejoining within 12 original or 15 altered steps. Among 152,168 edits on 184 cold-used eligible rows, 266 passed the bounded warm rejoin test and one altered the cold trajectory past that detector. It produced the rejected 32-cycle. A second screen on this cycle found twelve physical trajectory changes, all ending in a halt within the bound. A separate paired-helper test at the first separating bit screened 284,488 actions without a warm rejoin. These are bounded local families. The original warm checker reports no globally free transition row.
