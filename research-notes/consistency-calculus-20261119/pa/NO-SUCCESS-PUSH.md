# Removing the successful MP zero push

The original-return variant is a conventionally audited modification of PA196, conditional on the pinned PA196 source and arithmetic-runtime proofs. It still has 196 working states. It removes 19 source instructions and preserves exact blank startup. No Lean build or kernel certificate was produced for the modified table.

The literal artifact is `no-success-push-original-196.native.tm`, SHA-256 `c6afd73c24786f503153d7d3efb2199aab8f118a5b3107635edf9e46d37cdaa3`. Its only changed transition is `(164,1)`: the old `(write 1, Right, target 98)` becomes `(write 1, Right, target 114)`. All 196 working states remain in the table, with 392 transitions. Start 74, decoder entry 84 and halt 254 are unchanged.

## Source and physical checks

The removed source interval is 3773 through 3791, inclusive. It is the closed subtree at prefix `1010101110`, immediately followed by the D-to-T copy at prefix `1010101111`. The old `MPSuccessPush.push` contract sends `(T=0,W=w,scratch=0)` to `(T=0,W=pair(0,w),scratch=0)`, preserving all other registers. The preceding `MP.to_guard_result` contract already establishes T=H=scratch6=scratch7=0 on the successful branch. Therefore bypassing this push preserves all needed input conditions of the following copy.

Deleting the push and promoting the copy leaves 3,793 source instructions. All 4,933 surviving control edges agree with the old graph after renumbering. The only permitted edge into the deleted interval entered its first instruction. No edge from surviving code entered its interior. The comparison used both interval-based and arithmetic path resolvers.

State 164 has only one decoder context, prefix `10101011`. Replacing its right target removes precisely the push/copy selector bit. State 98 itself remains needed in many other contexts, so deleting this occurrence does not delete a physical state.

All 4,934 surviving primitive cases pass the exact symbolic simulation, including both decrement branches, arbitrary natural padding length, arbitrary registers, and interior decoder reentries. The arithmetic register routines are the pinned, unchanged PA196 routines. This uses their prior symbolic contracts; it is not a fresh proof of the full arithmetic backend.

From blank tape the edited table reaches the exact old full configuration after 58,154 steps: native state 84, head -2, and the same 66 marked tape cells. The edited transition is not visited before that point. The root agent independently repeated this check in `review/mp-no-zero-push-independent-startup.json`.

## Proof-word comparison

Only successful MP changes. For `y=d+x`, it now sends a matching store to `(y,w,y,0)` instead of `(y,pair(0,w),y,0)`. Failed MP, AX, Shift, the CC3 return and the scheduler are unchanged. Successful MP still derives y from its two proved premises and preserves all existing stack proofs, so soundness is unchanged.

The old words remain valid:

- `POP = AX(0,0,0); Shift^10`.
- `PUSH = AX(0,0,0); Shift^8; MP(0)`.
- `DISCARD = MP(1); AX(1,0,0); Shift^9; MP(0)`.
- `Offset(u)` is empty for u=0 and otherwise `MP(u)`.

PUSH uses only a failed MP comparison: the tested implication is 0 modulo 4 and its cache is a universal formula, 2 modulo 4. DISCARD uses two failed comparisons, first because `I(t,1)>0`, then because `I(U(1,0),0)>0`. Offset uses a failed comparison when u>0. POP has no MP. Thus their old total contracts survive, as do the axiom selectors and generalization word built from them.

For a modus ponens inference from a and I(a,b), first run `DISCARD; PUSH` to place an extra zero below both premises. After compiling and pushing the premises the store is

`(0, [a,I(a,b),0] ++ w, 0, 0)`.

The suffix `Shift; Shift; MP(b); POP` returns `(b,w,0,0)`. Its only possible early halt is the second Shift when a=1, which is already a refutation. The successful modified MP preserves the supplied zero; POP consumes it while clearing D. Induction on derivations therefore reconstructs the old compiler invariant. Prepending the unchanged PUSH gives a word that normalizes arbitrary incoming caches and begins with AX, as required by the old enumeration argument. All these word constructors are primitive recursive, so the same comparison is available internally in PA.

The root agent independently checked this proof-word argument, and this worker compared each branch claim with `PA196/Commands/Words.lean`. The ordinary-Con(PA) conclusion remains conditional on the pinned original numerical-calculus equivalence and scheduler proofs. No stronger reflection assumption is introduced.

## Limits and rejected variant

The specific bounded pair-fold search considered 103,140 transition variants over 25,921 ordered state pairs, with 111 full comparisons against 9,393 arbitrary-tape decoder cases. It found no state reduction. This is a result about that search family only.

The combined variant `no-success-push-pop-196.native.tm` also passes its 4,934 primitive cases, but halts from blank tape after 42,845 steps. Its automatic-pop return is rejected. It requires two zeros below the MP premises at the command level, since successful MP now consumes one existing stack entry before POP consumes another. The original-return variant above avoids that initialization failure.

The next accepted count remains 196. This edit does not meet the target of at most 191 states.
