# PA proof search with an automatic pop after AX and MP

This construction changes command semantics, while preserving which formulas have finite proof words. The new 196-state table is not a consistency machine from blank tape: its unmodified start 74 halts after 42,845 steps. Its normal-frame primitive simulation passes all 4,959 symbolic cases. A repaired initialization and a state reduction are separate outstanding tasks. The paper comparison below awaits independent review.

## Exact source and table change

Change source instruction 3799, path 101011, from CC3 to CB1. CC3 returned to source 25. CB1 jumps to 3810, which increments scratch 6 and enters the guard at the beginning of the source. Both successful and failed MP exits and the AX exit have H=scratch6=scratch7=0. The existing NIPGuard.guard_zero proof then reaches source 11 without changing T. StackDecode consumes the head of W into H and returns to 25. Hence this is precisely an automatic stack pop preserving T.

The literal change is native row (18,1): (write 0, Left, target 108) becomes (write 0, Left, target 302). All other rows remain unchanged. return-pop-302.native.tm has 196 working states. return-pop-302.sites.json has the same 3,812 source sites, with just the changed opcode. return_pop_probe.py checks every complete primitive from the canonical symbolic frame, both decrement branches, arbitrary natural gap and arbitrary register file, including interior decoder reentries. All 4,959 cases pass, with at most 515 symbolic steps per case. Other tested CB-entry targets 10 and 40 fail, so their matching opcode labels do not justify substituting their physical entry contexts.

Deleting state 18 outright would send AX and MP into the full Shift routine at 3800. That routine eventually erases the result and pops the stack, except when it halts. Its transient sum in H does not preserve the result after the guard. That cheaper direct deletion is a different construction.

## Changed command semantics

Write a store as (t,w,d,h), where w is a zero-tailed Cantor stack. Let pop(w) return its head and tail, with pop(0)=(0,0). The old Shift is unchanged:

S(t,w,d,h) halts if t+h=1; otherwise it returns (h,tail(w),d,head(w)).

For MP(x), set y=d+x. If I(t,y)=h, the new command returns (y,w,y,0), because the old success branch pushed zero and the automatic pop consumes it. Otherwise it returns (0,tail(w),y,head(w)).

For AX(c,x,y), set D=d+x and H=h+y. Let the eight old generated heads, in stack order, be

H6,H5,H4,H3,H2,H1,rho8(D,c,H,d),U(d,h).

The new command returns

(gate(H,D,c), [H5,H4,H3,H2,H1,rho8(D,c,H,d),U(d,h),t] ++ w, 0, H6).

The axiom families and formula codes are unchanged. Under the sound-store invariant, all generated heads are proved. In particular, U(d,h) follows by generalization from the incoming proved h. Automatic popping moves an already proved stack entry into H. Thus the ordinary sound-store invariant, proved top, proved cache H and proved stack, is preserved. The safety proof of Shift is the old one under consistency. No reflection principle is needed to reconstruct a finite numerical derivation from a finite command trace.

## Explicit proof-word constructors

Let A mean AX(0,0,0), M mean MP(0), and S^k mean k Shifts. Concatenation is execution from left to right. Define:

| Word | Definition | Exact total effect |
|---|---|---|
| C | A S^7 M | (t,w,d,h) -> (0,w,0,t) |
| Reset | C C | (t,w,d,h) -> (0,w,0,0) |
| Pop | A S^9 | (t,w,d,h) -> (t,tail(w),0,head(w)) |
| Push | A S^6 M C | (t,w,0,0) -> (0,[t]++w,0,0) |
| Offset(u), u>0 | Push MP(u) | (0,w,0,0) -> (0,w,u,0) |
| Offset(0) | empty word | (0,w,0,0) -> itself |

These statements include the zero-tail alias, and Pop covers underflow.

For C, after A S^7 the top is rho8(d,0,h,d), H=U(d,h), and stack=[t]++w. MP0 fails because I has residue 0 modulo 4 and U has residue 2. Its automatic pop yields exactly (0,w,0,t).

All these Shifts are safe for arbitrary input numbers. The gate, the six heads, and rho8 are multiples of 4, so a sum of adjacent entries among them cannot be 1. The next generated entry U(d,h) is at least 2, which also excludes a sum of 1. This proves the exclusions directly, without a consistency assumption or a restriction on the saved incoming t.

For Pop, after A S^8 the top is U(d,h), H=t, and stack=w. One more Shift is safe because U(d,h)>=2, and gives the stated effect.

For Push, start with d=h=0. After A S^6, top=H1(0,0)>0, H=rho8(0,0,0,0)=0, and stack=[U(0,0),t]++w. MP0 therefore fails and gives (0,[t]++w,0,U(0,0)). Applying C clears H while preserving that stack. For Offset(u)>0, Push inserts a zero. MPu fails since I(0,u)>0, and its automatic pop consumes that zero.

The constants used here are exact: U(0,0)=2, rho8(0,0,0,0)=0, and H1(0,0)=56,127,362,135,544. The last equality follows from ex(0,U(0,0))=5,297,516 and I(x,0)=2x(x+1). Only positivity of H1 is needed. The numeric checker separately asserts all three constants.

Reset is uniform in the incoming sound store. The first C changes (t,w,d,h) to (0,w,0,t), and the second changes it to (0,w,0,0). Both executions are total for all natural inputs by the preceding sum-one exclusions. They preserve the stack exactly. If the original top and stack are proved, every intermediate store remains sound by command soundness. Thus Reset supplies the normalized starting store for every numerical derivation without assuming a particular top, cache, or stack.

The constructors selecting the old axiom families are now explicit. Number the stack heads j=1 through 6 as H6 through H1.

- Head j at parameters D,H,A: Reset; AX(A,D,H); S^j; Pop^(8-j). This returns the selected head with the original stack and zero caches.
- Gate(a,b,c): Reset; AX(c,b,a); Pop^8. This returns gate(a,b,c), preserving the original stack and zero caches.
- Restricted rho8(a,b,c,u), with u<=a: Reset; Offset(u); AX(b,a-u,c); S^7; Pop. This returns the requested rho8 instance with original stack and zero caches.
- Generalize(i), from (a,w,0,0): Push; Offset(i); S; AX(i,0,0); S^8. This returns (U(i,a),w,0,0).

For the generalization word, Push saves a. Offset preserves it. The next Shift moves a into H while keeping top 0. AX generates U(i,a); after eight Shifts this is the top, with both caches zero and the old stack restored.

For a modus ponens derivation with antecedent a and consequent b, insert zero below the premises. Starting with any top and stack w, run Reset; Push to obtain top 0 and stack [0]++w. Compile the major premise I(a,b), Push it, compile a, and Push it. The resulting store is

(0,[a,I(a,b),0]++w,0,0).

The suffix S S MP(b) Pop returns (b,w,0,0), unless a=1 makes its second Shift halt earlier. The successful new MP preserves the saved zero, and Pop consumes it while clearing cache D. This is the exact padding needed; omitting the zero consumes the surrounding stack during normalization.

Induction on a numerical derivation now constructs a finite new proof word which either halts early or returns its conclusion with arbitrary incoming stack preserved and both caches zero. A refutation concludes 1; appending Shift halts. For an arbitrary initial store, Reset first supplies normalized caches without changing the stack. All constructors are primitive recursive, so this conventional proof-word comparison can be formalized internally in PA. Together with the old numerical-calculus comparison, it supplies the intended ordinary-Con(PA) connection for the *normal-frame source semantics*. It does not repair blank startup.

## Executed checks and remaining obligations

pop_command_words.py independently implements the exact numeric formula constructors and changed command semantics. Its 842 finite checks cover the three constants, C, Reset, Pop, Push, offsets, generalization, six-head selectors, gate selection, restricted rho8 selection and the MP suffix. The checks include top 1 and empty stacks. They corroborate the displayed algebraic proofs; they are not a substitute for the universal arguments. The root agent independently reviewed the macro algebra and MP padding. No Lean build was run.

The raw table cold-runs to halt at step 42,845. Therefore it is rejected as a blank-start consistency machine. The change has no accepted state saving yet. A repaired start must reach an appropriate normal frame and preserve fair proof-word enumeration, after which the command-level compiler above can be composed with the physical simulation.

The bounded decoder-fold search tried 103,132 row combinations across 25,921 ordered pairs of states. It performed 93 complete comparisons against 9,438 arbitrary-tape decoder cases. No candidate preserved the decoder behavior. This exhausts that specific family of one-state folds; it does not exclude other compiler layouts or semantic changes. Any later state merge must be rechecked against the changed decoder, including interior returns.
