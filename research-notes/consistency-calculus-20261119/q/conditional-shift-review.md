# Independent paper review of conditional-cache Shift

19 November 2026. Reviewed root's review/conditional-shift-compiler.md against the retained SearchCommands.lean, SearchMacros.lean, SearchCompiler.lean, SearchEnumeration.lean, SearchScheduler.lean, SourceSchedulerCommands.lean, AXSymbolicResult.lean and AXActualSpec.lean. The reference pin is jamesyc/BusyBeaver commit 8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0, ZF207/ProofSources.

Result: the abstract command compiler works for both guards described below, with one necessary final-observation change for the one-sided guard. The intermediate top in the N proof should be denoted T rather than asserted to equal r when r may be zero. That does not invalidate N's endpoint. No literal implementation, arithmetic runtime, startup, or state-count result is inferred.

## Guards and common endpoint

Outside a halt, S has endpoint

    (t,w,d,h) -> (if h=0 then t else h, tail(w), d, head(w)).

Two guards are under review:

* Sum guard: halt iff t+h=1.
* One-sided guard: halt iff t=0 and h=1.

The changed AX and MP run their original computations followed by this S. On an MP argument x, put v=d+x. Success before the final S is (v,0::w,v,0); failure is (0,w,v,0).

Thus successful MP ends at (v,w,v,0), except that the sum guard halts if v=1. The one-sided guard does not halt at this particular success boundary. Failed MP always ends at (0,tail(w),v,head(w)): the extra pop must not be omitted. Both computations start their implicit S with cache zero, so the failure case cannot halt.

AX before its implicit S has top g, cache zero, d=0, and stack [h1,...,h6,r,q,t]++w. Its endpoint is therefore exactly

    (g,[h2,...,h6,r,q,t]++w,0,h1).

The gate g and the first seven heads are 0 modulo 4; q=allCode(oldd,oldh) is 2 modulo 4 and positive. Hence this implicit S cannot halt under either guard.

The seventh head r has implication consequent itself an implication. The seventh stack expression in AXSymbolicResult.actualResult, under AXActualSpec.valuation, is exactly

    I(I(I(h+y,d),d+x), I(I(d+x,h+y),I(a,h+y))).

AXActualSpec.actual_spec identifies that expression with rho8Code a (d+x) (h+y) d. Therefore r cannot equal impCode(T,1), for any T: injectivity of the unchanged pairing would identify 1 with an implication code divisible by 4. This is the extra shape fact needed for P; whole-code divisibility of r alone would not suffice. This reads the actual symbolic emitter expression and its parameter mapping; it does not infer the constructor shape from synthetic test inputs.

## N and P, including zero heads and arbitrary caches

Let A=AX(0,0,0), and define

    N=A;S^7;MP(0),
    P=A;S^6;MP(1);N.

All AX parameters here are relative to the arbitrary incoming d,h, as the original command definition requires. No assumption d=h=0 is used in either helper.

After A;S^7 the exact store is

    (T,[t]++w,0,q),

where T is the last nonzero entry selected from g,h1,...,h6,r, or zero if all those entries are zero. In particular T is 0 modulo 4. When r is positive T=r; if r=0, S retains the previous top. Thus the displayed intermediate top r in the original prose is not an unconditional equality. Replacing it by T is sufficient.

Because q is 2 modulo 4, MP(0) must fail: impCode(T,0) is 0 modulo 4. Its old failure output is (0,[t]++w,0,0). Its implicit S then checks the safe pre-pop pair (0,0) and pops saved t. Consequently, for all incoming t,w,d,h,

    N(t,w,d,h)=(0,w,0,t).

Even t=1 does not halt here: it is read into the cache after the last guard test.

For P, after A;S^6 the cache is r, the stack is [q,t]++w, and d=0. The top again may retain an earlier head if h6=0. MP(1) nevertheless fails because r's consequent is not 1. Its implicit S gives

    (0,[t]++w,1,q).

Applying the just-proved uniform N contract yields

    P(t,w,d,h)=(0,[t]++w,0,0).

No intermediate guard sees the pair (0,1) or the sum-guard pair (1,0). Every scaffold top/cache is an implication or universal code until the final guarded pop, which begins at (0,0). These conclusions cover arbitrary incoming cache contents, including 1.

## O and D

Set O=N;S and D=N;N. After N, O's final S sees top zero and cache equal to the original t. Under both guards it halts exactly when t=1. Otherwise it returns

    O(t,w,d,h)=(t,tail(w),0,head(w)).

For t=0, the conditional branch retains N's zero top. For positive t, it selects cache t. Thus zero is not an omitted case. Composing N twice gives

    D(t,w,d,h)=(0,w,0,0)

without halting. The underlying w may be any numeric Cantor stack. The argument only uses decode(pair(x,w))=(x,w) and head(0)=tail(0)=0; it does not need a nonempty stack or a distinct representation of a zero head over an empty tail.

## Supplier indexing and the rho restriction

With incoming top zero, AX has already popped head 1 into the cache. After j explicit S commands, 1<=j<=8, the desired positive head j has become the top. This is j, not j+1, because the new AX includes the first S.

For j<8 the cache is head j+1 and the stack contains heads j+2 through 8 followed by the saved zero. For j=8 the cache is already the saved zero and the stack is w. There are exactly 8-j residual stack entries to remove. Therefore O^(8-j) gives normalized endpoint (head_j,w,0,0). The irrelevant cached head j+1 is discarded by the first N in O. Every positive supplied head is different from 1, so these O calls cannot halt. If the desired head is zero, D supplies exactly zero instead; no attempt is made to force a zero cache to overwrite a positive top.

For the gate, D;AX(a,x,y) leaves stack heads 2 through 8 and a saved zero. Eight O calls remove precisely those eight entries, preserving g and clearing the final cache. This gives (g,w,0,0). The gate is never 1.

From (0,w,0,0), P;MP(u) for u>0 uses the saved padding zero. Since impCode(0,u)>0, MP(u) fails against cache zero and its extra pop yields (0,w,u,0). For u=0 no command is needed. A restricted rho8(a,d,h,u) with u<=d is then supplied using AX(a,d-u,h) and head index 7. The inequality u<=d is retained. Nothing here licenses a larger rho schema.

Head 8 is a generalization of the old annotated cache, not an arbitrary new logical axiom. The GEN construction below installs the proved premise into that cache. Its use therefore respects the original soundness annotation.

## MP composition

Assume each recursively compiled premise either halts or returns its conclusion with d=h=0 and the same arbitrary underlying stack. The proposed word is

    D;P;Comp(I(a,b));P;Comp(a);P;S;S;MP(b);O.

The first P saves a padding zero. Ignoring the permitted case of a recursive early halt, immediately before the two explicit S commands the store is

    (0,[a,I(a,b),0]++w,0,0).

The first S pops a into the cache. The second either halts if a=1, under either guard, or returns

    (a,[0]++w,0,I(a,b)).

This remains exact at a=0. Successful MP(b) then has two cases:

* Sum guard: b=1 halts at MP's implicit S; otherwise the endpoint is (b,[0]++w,b,0).
* One-sided guard: MP's implicit S returns (b,[0]++w,b,0), including b=1.

The final O either observes b=1 and halts, or pops the padding zero and returns (b,w,0,0). Thus the endpoint-or-halt induction is valid under both guards. Without the initial padding zero, O would consume a cell of the arbitrary underlying stack; the padding is necessary for the stated uniform contract.

## GEN composition

After Comp(a), use P;(S if i=0, otherwise MP(i));A;S^8.

P leaves (0,[a]++w,0,0). For i=0 the next explicit S returns (0,w,0,a). For i>0, MP(i) fails at impCode(0,i) against cache zero and its implicit S returns (0,w,i,a). Neither branch halts, even when a=1, since its pre-pop guard sees (0,0).

A now has eighth head allCode(i,a) and saves the current top zero. Eight explicit S commands select that positive universal code and pop the saved zero, giving (allCode(i,a),w,0,0). All preceding scaffold entries avoid either guard. The argument does not inspect any cell of the preserved underlying w.

## Uniform AX-first word and the guard-dependent observer

The base suppliers, MP, and GEN therefore give a command word depending only on a finite derivation, uniformly in the incoming store. For a derivation of goal 1:

* With the sum guard, append S to observe the returned (1,w,0,0).
* With the one-sided guard, append O instead. Appending S is insufficient: the concrete store (1,0,0,0) is a fixed point of that S and does not halt.

Prefix D to either complete word. D begins with AX(0,0,0), is total on every incoming store, preserves w, and normalizes t,d,h. This gives a single AX-first word that halts from every incoming command store, including retained nonzero caches.

The AX-first numeric encoding bound in SearchEnumeration is syntactic and unchanged. SearchScheduler.uniform_candidate_eventually and uniform_ax_word_search use only evaluation composition, the existence of a uniform halting candidate, and the unchanged word encoder. Their abstract argument therefore applies after replacing commandEval and the soundness lemma by the new ones. It does not automatically establish SourceSchedulerCommands.FetchCommandContract for a modified source program. That still requires the exact positive-time command endpoint and retained boundary registers.

The later variants in root's note also pass this same paper check: guard h=1 alone, and guard (if h=0 then t else h)=1. All helper guard boundaries still avoid goal 1, while O observes input top 1 in either variant. Successful MP with b=1 halts immediately under the selected-top guard and reaches the final O under the cache-only guard. Appending O is a uniform final-observation choice for all four guards. This does not identify which guard any physical implementation uses.

## Review boundary

For sound stores, conditional S selects an already annotated entry rather than a numeric sum. Either guard's halt condition supplies an annotated goal-1 entry. AX and MP add exactly the old justified formulas. This supplies the local syntactic soundness cases. The constructions and finite scheduler induction are available in ZF.

I found no logical defect in the abstract compiler after the intermediate-T wording correction and the one-sided guard's final observer change. This review neither checks the proposed binary source patch nor proves its unbounded arithmetic runtime or blank initialization. It does not infer any literal state count from the command construction.

## Membership observer, relative to the accepted ZF comparison

I independently checked the argument in review/membership-observer-zf.md at the paper level. The inputs are the unchanged accepted all-assignment soundness theorem for the numerical calculus C in coded ZF models, and the unchanged accepted ZF-internal bridge from ordinary ZF inconsistency to C deriving code 1. This paragraph does not reaudit those two inputs.

The retained pinned NumericSemantics.lean directly confirms memCode(a,b)=4*cantor(a,b)+1 and eqCode(a,b)=4*cantor(a,b)+3. Its evalCode_mem theorem identifies the former's meaning with mem(s(a),s(b)); there is no additional distinctness condition on the two variable indices or on an assignment. Its rho8Code definition also directly confirms the consequent-implication property used above. The retained file has SHA-256 c2a2b645cbdeb6145a6297f786117be8bd8d4a683cc6915c6e4b39b0e1412017.

Inside ZF, suppose C derives memCode(a,b) and suppose ordinary Con(ZF). Countable-language Henkin completeness gives a coded nonempty set model M of ZF. Choose one element m of its domain and use the assignment s(n)=m for every variable index n. The all-assignment soundness input and evalCode_mem give M's membership relation R(m,m). Pairing and Foundation in M imply that no domain element is R-related to itself, a contradiction. Thus ZF proves that any C-derived membership atom implies ordinary ZF inconsistency. The model can be externally ill-founded; the proof only uses its satisfaction of the ordinary ZF axioms. It requires neither a transitive model nor an external arithmetic truth predicate. The countable Henkin construction requires no additional axiom of Choice.

The final contradiction can alternatively use the empty-set element of M for m. That observation only shortens this last step; it does not remove any irreflexivity assumptions already used in the accepted soundness theorem. Crucially, validity under one restricted assignment would not suffice. Constant assignments must be among the assignments covered by soundness.

Conversely, ordinary ZF inconsistency gives C deriving 1 by the existing internal bridge, and 1=memCode(0,0). Hence, within ZF,

    (there exist a,b with C deriving memCode(a,b)) iff not Con(ZF).

For the new S guard h modulo 4 = 1, N and P retain their exact total contracts. Every checked head in their internal computation is an implication or universal code, with residue 0 or 2. The saved arbitrary top enters the cache only after the final guard. D remains total because its second N begins with AX, not a fresh S that would inspect that saved top. O now halts exactly on input top congruent to 1 modulo 4; otherwise it keeps its stated endpoint. Cantor surjectivity identifies every observed numeric code with an actual membership atom.

The suppliers still return their intended implication or universal codes. In the MP compiler, observing a membership premise or consequent is an allowed early halt because it is already derived in C. In GEN, an arbitrary proved premise can enter the cache without an immediate S guard: the next AX replaces it by the justified emitted formulas before AX's implicit S. Appending O still observes a compiled goal 1. Therefore the endpoint-or-halt induction remains sufficient for completeness. The soundness invariant must now conclude that a finite C proof of some membership atom exists, followed by the ZF-internal argument above. It need not extract a C proof of code 1 directly.

Observing all odd codes would be unsound: it also accepts equality atoms, including reflexive equalities. This membership-only review is specific to the requested ZF metatheory and supplies no PA or B transfer. It also does not justify a literal source implementation, a cold bootstrap, or a state reduction. In particular, a bootstrap that exposes an unannotated membership code before establishing the source invariant remains invalid.
