# Coordinator review of PRA243

27 November 2026. This review concerns the whole composition from the frozen ordinary first-order PRA predicate to the exact 243-state table and back, with literal flat histories.

## Binding and disposition

The reviewed complete TeX has SHA256 df8bdb201f090816920e10f9d0bb788d955cb17cd25d778bd057039b03efe843; the 24-page PDF has SHA256 913c54baf527a77f8755ee021c0aff4f8191b5ed8411c87f987ce770afbc4466. The table SHA256 is 1a6dfa35fc90332e7044f9f524ec2711928eb9f65aae6d4f06b2bf3d5f2d532d. The original 48-file candidate manifest is d4dd05443ac2e1740bca4d96f813d3ed1e766c9461552aaf55a0a4c249a71a4c.

The assembled paper supports the stated PRA-internal equivalence with ordinary Con(PRA), at Protocol_A tracked author-verification standard. This is a mathematical assessment together with exact computational replay. It is not a Lean theorem or independent human review. No known necessary mathematical or source check remains open for this exact release.

## Ordinary proof calibration

I read the exact ordinary syntax and history convention, the Herbrand construction and adapters, ordinary-to-equational proof, both H11 comparisons, command compiler and scheduler, constructive reverse extraction, and literal time argument. I also inspected the nine-rule equation checker and the symbolic literal-checker definitions.

The target allows arbitrary first-order proof intermediates. Induction is the full quantifier-free schema with parameters, including the empty list, over all finite primitive-recursive descriptions. The candidate does not substitute equational consistency for ordinary consistency without a comparison. Its pure logical translation replaces each induction use by a universal counterexample-witness matrix, then cuts are removed before ground matrices are Booleanized.

The cut constructor is uniform primitive recursive. Inversion and mix are fixed routines on original finite subtrees, with explicit renaming and side-context restoration. A largest-rank pass processes the original proof in postorder using those already-defined routines; ordinary iteration over the initial rank completes it. Fixed PR majorants bound the intermediate strings. This avoids an unjustified closure under arbitrary recursive parameter substitution and does not claim a uniform elementary bound in proof rank. Prefix-check Boolean predicates allow quantifier-free induction in PRA. The ground-extraction labels retain actual axiom origins and tuples, including duplicates and empty prefixes.

The four fixed equation seeds supply diagonal equality, successor subtraction, equality at zero and a mask equation. The uniform Boolean compiler uses a two-case mask calculation for arbitrary supplied function symbols. It does not evaluate those functions. Equality is Booleanized uniformly, so substitutions commute. The induction witness R(n)=p(0) AND NOT p(n) AND NOT D(n) has the claimed zero base and successor recurrence. Its Goodstein application consumes three actual preceding equations. Pure first-order logic derives the source induction axiom from that witness matrix.

The equation-to-H11 map derives right identity rather than assuming the deleted twelfth schema. Its tuple convention uses the identity map for a singleton tuple. Nullary-outer composition is removed by structural lifting, not by evaluating closed terms. A separate parameter-free recursion adapter passes index and previous value correctly; an unused parameter handles Goodstein's context convention. The final source equation 0=1 first gives Z=SZ and then, by iteration uniqueness and pairing projections, gives the required Z=S, whose raw target is 82.

The reverse raw-term decoder accepts arbitrary numerical axiom parameters. It does not require forward-encoder well-formedness. Children decrease; unused atoms decode to zero; the sole composition collision C(0,0)=0 is handled by a fixed ordinary pointwise equation. Horn-spine annotations exclude the raw zero implication alias from genuine proof formulas. Interpreted iteration uniqueness uses ordinary quantifier-free induction with its parameter. No consistency assumption enters either direction.

The independent review separately checked this mathematical calibration and 822 equation rows plus 47,229 supplementary H11 rows. Its exact manifest is 7155455f51b816ab63eb51324ceeb267881f2e672723b168a14e3a10ed89ca47. Its scope excludes the physical audit. The author's later mask and H11 certificates are additional evidence, not retroactively inserted premises of the frozen paper.

## Commands, scheduler and reverse witness

The literal source emits exactly eleven schemas, a proved dummy equality, and the saved top. The source binder covers all 3,954 sites exactly once and checks the resulting symbolic expressions over arbitrary operands, including zero.

The stack adapters account for the guarded Shift. Axioms and genuine Horn implications have codes at least two. POP and PUSH preserve arbitrary bottom stacks. The universally halting word first clears both caches, then compiles a proof over the actual carried store. It does not assume that an earlier candidate reset the stack. Its encoding lies beyond the actual counter start 4, and residual parsing strictly decreases. All preceding candidates are bounded by a primitive-recursive iteration.

For the reverse direction, each stored item carries either a literal-zero annotation, a distinguished gate annotation, or an actual Horn proof with a spine. Successful MP on a gate exposes a proof of the exact false target. Successful MP on a genuine proof has a genuine equality minor. A still-annotated Shift cannot see a sum of one. This constructs a witness from a halting trace; it does not induct on the unbounded predicate that a derivation exists.

## Physical implementation and finite evidence

The full-file invariant retains all nine registers and a finite spare suffix. Marking, decrement and increment have explicit unary-scan invariants. The zero decrement case needs a following field; the initial spare suffix and its preservation supply it. Increment appends a field rather than assuming an infinite register file. The paper bounds each file routine by a fixed linear expression in the actual finite file width.

The symbolic dispatcher expands affine scans into their actual number of literal steps. Its only boxed routines are the separately proved file operations. The supplied checker binds the 45 protected rows, all 5,117 source/branch contracts, all 244 labels in the dense/sparse conjugacy, and all 128,704 startup steps. Normalization removes only tape representations of the same exterior; it is not a time shortcut in the final witness. Every source operation has positive literal duration. The maximum symbolic case length is 533 and the finite outside-span constant is 86. The displayed PR execution bound therefore covers a full rectangular literal trace.

The four portable commands passed an initial isolated replay. The final publication-copy replay checked 70 pinned files: 48 candidate, three drafting, and 19 independent-review files. Six commands reproduced all six stored output receipts exactly. This includes both independent certificate checkers. The negative controls reject malformed proof endpoints, wrong register/emitter operations, incorrect frame/effect contracts and a redirected accepting edge even when both conjugate tables are changed consistently.

The coordinator rendered and inspected all 24 pages of the final PDF. No clipping or missing proof section was found. The render manifest is retained. The complete paper and executable finite evidence are included unchanged, with their historical candidate status text and the subsequent disposition in this review.

## Limits and preserved findings

The prior proof-existence truth invariant, deleted right-unit schema, final-target mismatch, nullary/empty-parameter cases and carried-store scheduler issue are all recorded in the findings ledger and addressed by the displayed arguments. The original candidate and earlier PRA10832 release remain identifiable. Full executable uniform proof translation and Lean formalization are not claimed. The paper gives a PR bound, not an elementary bound or a small halting-time estimate. Smaller experimental variants require separate physical proofs and are not promoted by this release.
