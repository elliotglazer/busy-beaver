# Proof-word compiler for the ZF push-return protocol

19 November 2026. Conventional root review of zf/push-return207.tm,
SHA256 b790edc0534d1ce8c2eb651b84d9fe6eee1f6dd5beb4bd6a8f5a52d1a4eed428.
This proves the changed command-level calculus comparison and records the
independently checked literal edit and boot. It does not claim a <=206-state
result or a fresh Lean certificate.

## Exact changed commands

Write a store as (t,w,d,h). Stack notation [x1,...,xn]++w means the pinned
Cantor cons encoding, with the actual arbitrary natural w as its tail.
Let L be the old AX head list followed by the saved old top.

The old AX command returns (g,L++w,0,0). The changed return first pushes g,
clears top, and then performs the original Shift. Its endpoint is

    new AX: (0,L++w,0,g).

Successful old MP returns (v,[0]++w,v,0). The same changed return gives

    new successful MP: (0,[0]++w,v,v).

Failed MP still returns (0,w,v,0), because its source branch does not visit
the replaced return. Explicit Shift is unchanged: it halts if t+h=1;
otherwise it returns (h,tail(w),d,head(w)). The internally added Shift sees
top and cache both zero after Push, so it does not introduce a new halt.

These command contracts follow by composing the published arbitrary-register
Push and Shift contracts with the unchanged AX and MP prefixes. The root
source audit checked every retained control edge and the closed copied Push
subgraph, rather than inferring the contracts from sampled values.

## Soundness

Use the old finite-derivation annotation on top, cache, and every stack
entry. AX now puts the justified gate in cache and truth in top. Successful
MP puts its justified consequent in cache and retains the automatic truth
entry on the stack. Failed MP and explicit Shift have the old argument.
Thus every new command preserves the annotation or yields a derivation of
the goal through the unchanged test t+h=1. No consistency assumption is
needed for this finite syntactic extraction.

## Unchanged helper words

After AX, compare two explicit Shifts. Both old and new paths finish with
head1 in top, head2 in cache, and the same remaining stack and zero d.
The first comparison differs before that endpoint: the old second Shift
tests head1, whereas the new second Shift tests g+head1. Both are safe
because the actual gate and head1 codes are 0 modulo 4. The first Shift
is safe because g is 0 modulo 4. These are the exact residue facts in
SearchMacros.lean, not an assumption that arbitrary top codes are safe.

Consequently every old AX block followed by at least two Shifts has exactly
the same endpoint and subsequent observation behavior. In particular

    POP = AX000; Shift^10
    PUSH = AX000; Shift^8; MP0
    DISCARD = MP1; AX100; Shift^9; MP0

keep their old contracts. The MP uses inside PUSH and DISCARD fail for the
same numerical reasons as before: an implication code is 0 modulo 4,
while the compared universal code is 2 modulo 4, and the initial MP1 has
positive implication code compared against zero. J(u), the normalized
numeric-parameter word, also uses a failed MP. Thus all old head selectors,
the restricted rho8 supplier, and GEN keep their exact endpoints.

## New gate supplier

From (t,w,0,0), first DISCARD gives (0,w,0,0). For desired parameters a,D,H,
execute AX(a,D,H), then one Shift. This yields

    (gate(a,D,H),[head2,...,head8,0]++w,0,head1).

Eight POPs remove precisely those eight stack entries. POP preserves top,
clears d, and caches the removed entry. The last entry is the saved zero
top, so the result is (gate(a,D,H),w,0,0). All intervening helper words
retain their established arbitrary-cache contracts. This supplies each
nonlogical gate axiom with the old compiler invariant.

## Modus ponens compiler

Use the padded construction from mp-no-zero-push-compiler.txt. Given
compilers for I(a,b) and a that preserve an arbitrary underlying stack and
return zero caches, the new word is

    DISCARD; PUSH; Comp(I(a,b)); PUSH; Comp(a); PUSH;
    Shift; Shift; MP(b); Shift; POP.

Immediately before the final five commands the store is

    (0,[a,I(a,b),0]++w,0,0).

The first two Shifts either halt early when a=1 or place a in top and
I(a,b) in cache, leaving [0]++w on the stack. Successful new MP returns

    (0,[0,0]++w,b,b).

The next Shift either halts when b=1 or returns (b,[0]++w,b,0). The final
POP removes the deliberately supplied zero and gives (b,w,0,0). Thus the
same induction on finite calculus derivations proves completeness of the
new command search. Early observation of the goal is allowed throughout.

Append Shift to a compiler for goal 1. Prepending unchanged PUSH makes
the resulting word AX-first and successful from every incoming store,
as required by the scheduler's retained-caches convention. These word and
derivation constructors are primitive recursive, available in ZF.

## Physical edit and finite initialization

The only literal edit is native row (17,1), from (0,L,94) to (1,R,18).
The source replaces CC3 at ordinal4328 by the existing closed19-instruction
Push block. Root independently reconstructed the published source,
checked5642 retained control edges and25 copied Push edges, and counted
207 working states with414 transitions.

Root's direct literal simulation from blank, without importing the worker's
simulator or frame parser, reaches the independently constructed full tape
after95210 transitions. It has control74, head-2, sourcepc25/address100000,
gap60, first nine physical fields [0,0,0,0,0,0,2,0,0], and38 spare fields
equal to1. Thus all logical registers are zero except enumeration counter2.
The exact90 marked cells are recorded in push-return-independent.json.

The worker separately checked all5668 symbolic instruction/branch cases,
including8716 interior decoder entries, using the reviewed original
arithmetic-runtime contracts. This is stronger than initial-prefix tests.

## Enumeration from the new boot

The pinned public SearchEnumeration.lean proves ax_word_candidate_bound:
every AX-first encoded word has candidate number encodeWord(word,0)-1 at
least2. SearchScheduler.lean proves uniform_candidate_eventually and then
uniform_ax_word_search, with exactly first=2 and an arbitrary retained
store. The latter proof uses the AX-first bound and word_candidate, not a
claim that a search starting later enumerates every smaller word.

The proofs adapt to the new command evaluator without changing the word
encoding. Induction on offset says either an earlier candidate halts or
the scheduler reaches the uniform halting candidate with some retained
store. The compiler above works from every such store. This is precisely
why the first-two-candidates omission is harmless here.

SourceSchedulerCommands.lean defines boundary(n,l,s) with sourcepc25,
physical counter register6=n, cursor register1=l, top register2=s.t,
stack register0=s.w, d register3=s.d, and cache register7=s.h. The new
boot matches n=2,l=0,s=zeroStore on all program registers.

Its FetchCommandContract requires positive source time for each completed
fetch/parse/command and the exact next boundary, or termination for a
halting command. The fetch, parse, and counter/cursor source subtree100
is unchanged. The changed AX and successful-MP contracts follow by the
closed Push/Shift composition above. Both routines terminate on arbitrary
natural register inputs. Their added steps are positive, and their exit
is still the same boundarypc25. Thus the same residual strong induction
and candidate_contract_of_fetch proof apply to the changed source and
changed evaluator. Their proof uses no special property of the old gate
or old successful-MP return value.

Only registers0 through8 occur in CI/CD instructions. The unused spare
physical fields are covered by the arbitrary valid-register-file/tail
primitive contracts; no program instruction reads them. Projecting to
the first nine fields gives the boundary just described. They must not
be confused with the retained proof stack W, which is register0 and is
exactly zero at the boot boundary.

The source theorem source_scheduler_iff then has the same paper proof
for the modified definitions. Composing it with the finite boot, full
symbolic primitive contracts, and command compiler gives the same
numerical-calculus halting equivalence at the conventional level. This
remains conditional on the already reviewed pinned arithmetic runtime
and its unbounded frame contracts, as are the retained baseline variants.

The ordinary ZF consistency comparison is the existing ZF-internal
comparison for that unchanged numerical calculus. It is not a new
theory-strength claim. All finite constructions and the scheduler
inductions are available in ZF. The state count remains207.

Pinned sources, inspected directly in this review, are at commit
8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0 under ZF207/ProofSources:

- SearchEnumeration.lean, ax_word_candidate_bound.
- SearchScheduler.lean, uniform_ax_word_search.
- SourceSchedulerCommands.lean, boundary, FetchCommandContract,
  candidate_contract_of_fetch, and source_scheduler_iff.

Copies are retained in review/zf-emitter-reference. No new Lean theorem
or independently replayed full kernel certificate is asserted.
