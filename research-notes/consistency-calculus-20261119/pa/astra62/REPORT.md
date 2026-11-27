# PA191 research

**Current target: PA184.** The machine must have at most 184 working states, and PA must prove that its blank halting statement is equivalent to ordinary first-order PA inconsistency. Earlier references to PA191 record the previous target.

The retained PA machine has 196 working states. PA proves its blank halting equivalent to ordinary first-order PA inconsistency on the reviewed paper argument relative to the pinned compiler contracts. This track has produced no smaller qualified table.

The original fourteen-row typed SK prototype treated fixed axiom symbols as substitutable. Its two-command regression derives false. The fixed checker accepts exactly the declared metavariables of each row. The defect concerns the earlier SK prototype only. The PA196 publication is independent.

The new descent calculus derives universal quantification and unrestricted induction from ground predicate instances using d(P), the predecessor of P's least counterexample with default zero. All arithmetic parameters survive. The twelve-row version uses two descent schemas and derives equality reflexivity from add-zero plus equality substitution. The eleven-row variant combines the two schemas into P(0)→((P(dP)→P(S(dP)))→P(x)). At x=dP, Peirce recovers the first original schema. The second follows by weakening P(S(dP)). The ordinary-PA forward and reverse paper analyses, including the nested bracket substitution identity and erased type coherence, are in TRANSLATIONS.md and the independent root reviews. The checker retains only contextual SK conversion.

| Cost | Twelve object schemas | Eleven object schemas |
|---|---:|---:|
| Direct register emitter, balanced (instructions / DAG nodes) | 4,586 / 200 | 4,509 / 200 |
| Direct emitter, best sampled six-zero layout | 4,586 / 167 | 4,511 / 168 |
| All ground Horn rows including type and conversion checking | 33 | 32 |
| Complete Horn register program (instructions / DAG nodes) | 13,721 / 421 | 13,587 / 417 |

HORN.md gives the three-parameter Horn typing join, exact raw conversion rules, numerical tags, inherited scheduler contracts and direct binary simulation. The twelve-schema Horn reference has 66,999 graph-reachable working states and 133,998 transitions; it costs far more than PA196. Reopening its compressed table reproduced blank startup in 76 steps and 17,652 complete-output opcode/branch fixtures, together with all 657 surviving source control-flow sites. Independent end-to-end qualification, including the source macro and generalized head-selector contracts, remains open.

A separate bounded test on unchanged PA196 assigned independent candidate actions to different incoming edges of each multiply-entered decoder state. The 9,601 baseline/startup contexts cover 4,959 source primitive/branch cases and their interior decoder entries. For a single edge context, each replacement had to rejoin the original output state/tape/head by the first decoder exit within fuel 110, using original transitions thereafter. The search rejected all 80 eligible states. It tested 137,200 actions and made 319,511 suffix comparisons. This excludes independent replacements under that conservative local condition, not coordinated edits in which multiple changed rows cooperate within one decoder traversal.

The next near-target question is whether a coordinated change to the working PA196 numerical calculus or command layout can remove five physical states. The 167-node figure for the new descent emitter excludes most of a proof search. The measured Horn compilation rules it out as a useful estimate of all-in cost on this backend.

A joint search also treated both incoming rewrites as unknown simultaneously, allowing them to invoke each other. All 49 decoder states with exactly two external incoming edges failed the bounded first-exit checks.

Two near-baseline experiments separated the PA196 gated conjunction onto the existing proof stack. On a failed guard, the added source branch discards either one or two provisional stack items. On success it restores the gate top and preserves the separate conclusions. The one-item version has 204 physical states and passes 4,946 complete primitive cases. The two-item version has 205 physical states and passes 4,929 complete primitive cases. Both reproduce the exact old blank frame at step 58,154. Their higher count rejects this implementation for PA191.

CARTESIAN.md now gives a total unary-environment calculus for ordinary PA. Its native right-composition rule reuses the published generalization instruction. It has no separate typing checker or SK conversion machinery. The original 25-row spelling costs 336 whole-source nodes. A disjoint-coordinate recoding lowers this to 328 nodes and 8,459 register instructions. Its conventional comparison is submitted, pending independent review. A 22-row tagged-applicative alternative cost 356 nodes. These are source prices.

ITERATION.md reduces the six Peano/recursion rows to two iterator equations. It derives addition and multiplication using fixed closed descriptors, successor disjointness with an iterated zero test, and injectivity via predecessor. The resulting 21-row whole source has 7,208 instructions and 303 nodes. A separate 22-row direct universal-quantification variant has 7,262 instructions and 305 nodes.

The sixteen-row right-stable iterator derivation and its exact assumptions are recorded in STABLE16.md. Root independently checked seventeen symbolic lemma certificates with 4,964 axiom/MP lines, including the quantified environment substitution. The native transfer in COUNTING-JOINT.md adapts the handoff bounded-joint congruence to PA's global equality and composition, preserving the full set of conclusions. One order-sensitive three-register row implements both congruences. A split in the native SWAP handler implements theorem-level right composition. The complete shared program has 6,337 register instructions and the measured table has 353 reachable working states. The 15,601 decoder cases and exact blank startup pass. This is an implementation receipt; no unbounded physical proof for this table or PA191 result is claimed. The qualified baseline remains PA196.


The PA184 round returned to the qualified PA196 kernel. One AX field selects equality or membership for a single atomic vacuity; the two selected heads reconstruct the old bundled head by fixed classical propositional proofs. The complete candidate has 3,501 register instructions, down 311 from 3,812. The 223-state table matches blank startup but fails a symbolic instruction contract at PC2204, so it is rejected. The 213-state unchanged-calculus control passes 4,889 primitive cases and exact blank startup. See PA184-SELECTED-VACUITY.md and PA184-RECEIPT.json. PA196 remains the qualified baseline.
