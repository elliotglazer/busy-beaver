# Supporting arguments from the 133-state predecessor

This is a source selection for reading the written proof. Start with [dynamics](dynamics.md), [the arithmetic transfer](transfer.md) and [the file invariant](physical.md). The [source list](SOURCES.md) identifies the public input by digest. The table, compiler and Lean files in this subdirectory concern **133 states only**. They are supplied for source inspection. Scripts and transcripts for rebuilding the historical release are outside this proposal. The current proof replaces the installation and disposal of surplus. Historical module names refer to the unchanged prior mathematical objects.

## Checks that matter


* Start on the all-zero integer tape at state and head 0. The 266 actions cover working states 0–132. Count the sole halt move `44 0 0 L 133`. In physical.md the final local 0001 identity takes four moves through 5, 32, 31, 28. This already corrects an earlier six-move transcription.
* At steps 311720 and 430128 the head is −10 in state 128, with addresses 3158 and 598 respectively. Both cuts have seven blocks. The first W test succeeds by splitting positive S, equivalent to virtual W=1 with S reduced by one. Tail 49 becomes 48. MODE and sixty nips expose 2 only when empty-stack reset preempts observation. Review both decrement continuations, including failed tests of known-zero O or L. In dynamics.md the header occurs once per axiom command. Odd headers can be unproved. Only even safe observations must be generated, and the alarm accepts exactly 2.
* In lean/Result133.lean, `Blank133.exact_run` links literal halting Hₘ to generation F of 2. The pure model excludes halting. Divergence supplies NFU with Frege Infinity. The final pure equivalences explicitly assume `Forward.ArchiveTransfer`. Check `NFUCut.Model.dom_isNF` in the pinned archive's logic/src/NFUInterpretsNFEq.lean, including nfDom, nfEps and assignment slot 103. The signatures agree on paper. Combined elaboration with the upstream Mathlib development remains open.

## Written proof obligations

Review transfer.md for **PA ⊢ Ref(V) → F → Hₘ** on internal codes. Check cut elimination and Herbrand extraction for the fixed universal theory V, the fixed-formula list induction at nonstandard lengths, and compiler, progress and trace induction. Treat ≡ as a predicate. Substitution into the witness h would invalidate the argument.

Con(NF) gives Con(V) and actual divergence. V interprets NF by fixed formulas, and NF interprets PA by finite cardinals without AxCount. Thus an NF proof of divergence would give V a proof of its interpreted consistency. Check the diagonal sentence using the code of its translation and positive introspection via formalized Σ₁ completeness and fixed translated arithmetic axioms. Interpreted second incompleteness excludes that proof. For each M, a finite prefix proof, determinism and the proposed bound would prove divergence, also after padding with unused states. This numerical argument remains written mathematics.
