# What a boot-only repair cannot fix

The direct206 return deletion first differs literally from207 at step8272,
native row(11,1). At the preceding decoder entrance, step8268, both runs
execute CD3 with the same logical registers and gap26. The shorter source
address initially changes the timing, not the register operation.

The substantive divergence occurs at the deleted return. The old run
reaches CC3 at step25066 and returns to the scheduler. The206 run reaches
the Shift tail at step25140. Both have logical registers
`[counter0,T0,W1,mode0,D0,H0,scratch0,scratch0,cursor0]` at this point.
The extra stack pop exposes code1 from the bootstrap's W. Counter1's next
Shift then observes that code and halts. The machine stops after44441
transitions. It never reaches a source frame with gap at least48. The
old run reaches its normalized counter2 frame after58616 transitions.

These exact bounded traces are in fallthrough-boot-trace.json. The early
register parsing is diagnostic: it does not assert that the short-gap
bootstrap configurations satisfy the full warm-frame theorem.

## Exact command effects of the direct deletion

Write `dec(w)=(head(w),tail(w))`, including `dec(0)=(0,0)`, and let
`L=[h1,h2,h3,h4,h5,h6,rho8,all]` be the old AX head list. Direct deletion
composes old AX or MP with one old Shift; explicit Shift stays unchanged.
For arbitrary natural input store `(t,w,d,h)`:

- MP with operand x sets v=d+x. On a successful equality test, it halts
  if v=1; otherwise its endpoint is `(0,w,v,0)`. It has discarded v from
  the theorem registers. On failure its endpoint is
  `(0,tail(w),v,head(w))`.
- AX with operands a,x,y computes the same gate G and the same list L as
  before. Since G is never1, it cannot halt at this extra Shift. Its
  endpoint is `(0,foldr pair (tail(L)++[t]) w,0,head(L))`.

For an explicit normalized example, start at `(0,0,0,0)` and execute
AX(1,0,0). The original gate is the nonlogical pointed-hull instance
`pointedGateCode(1,0,0)`. Before the extra Shift it is in T; afterwards
T=0, H=head1Code(1,0,0), and W contains only heads2 through8 plus the
saved zero. The gate has not been stored anywhere for later MP.

SearchMacros.gate_ne_one and gate_mod4 establish the gate test used here.
The statements above follow directly from SearchCommands.commandEval and
Cantor.decode_pair. They do not depend on how blank initialization works.

## A specified family of impossible boot-only repairs

Consider repairs that alter only a finite bootstrap and then enter the
unchanged direct-fallthrough source with a normalized store whose T, H,
and every stack entry have proofs in the fixed coreContext. That context
is exactly `[zfrRefl,zfrEqElem,zfrSym,zfrPair,zfrFoundation]`, as pinned in
CoreAxiomTemplates. These are not merely propositional axioms.

At every command boundary the following invariant holds: each theorem
register and stack entry has a coreContext proof. The six head templates
and rho8 preserve it by the core_* theorems. The eighth AX entry is a
generalization of the previously proved cache. Old top is merely saved.
The pointed-hull gate need not have a core proof: it is transient, cannot
equal1, and is discarded before the next boundary. Failed MP and Shift
only move already justified entries. Successful MP would have a core
proof of its consequent; consequently its possible v=1 halt would be a
core contradiction. This proves nonhalting assuming consistency of that
fixed core, uniformly in the enumeration schedule.

ZF proves this core consistent using its set of hereditarily finite sets
with ordinary membership as a set model. Pairing, Foundation and the
equality axioms hold there. This uses set-model satisfaction inside ZF,
not an arithmetic truth predicate inside PA. Therefore ZF proves the
repaired machine does not halt. If ZF is consistent, such a machine
cannot also have a ZF-provable equivalence to ordinary not-Con(ZF), since
that would make ZF prove its own consistency.

This obstruction applies precisely to the stated family. An initializer
that seeds additional nonlogical formulas needs its own proof of
soundness and completeness; it is not covered by the invariant. Nor does
the argument rule out changing the later command or observation protocol.
It shows why suppressing the single cold false alarm is insufficient.

## A protocol that preserves the missing output

Replacing the old return by the existing Push block, then taking the old
Shift, preserves the result in H. It gives the new push-return207 table,
with a different finite bootstrap that does reach a valid counter2 frame.
This changes the warm source contracts deliberately. It is documented in
PUSH-RETURN-PROTOCOL.md. Its count is207; it is not a206-state repair.
