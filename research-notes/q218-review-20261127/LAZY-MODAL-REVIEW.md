# Independent reachable-modal and simultaneous-deduction review

27 November2026. Additive acceptance of a source component. No blank-machine result is claimed.

Main code pin: ../q218-interface-20261127/lazy_modal.py, SHA256 d3a5797052fa0a642465cc1145c1577882332e6e918c1e5b215571f351949fa8. The complete tested set is in LAZY-MODAL-REVIEW-SNAPSHOT.json.

## Simultaneous deduction

The new transformer is correct for its advertised local packets: assumptions, unreferenced logical axioms/global theorem stubs, and MP. It rejects referenced nonpropositional rows in the simultaneous branch. It is not an unrestricted deduction theorem across arbitrary GEN.

Let H(A)=h1->...->hk->A. A hypothesis hi obtains H(hi) by one discharge plus K-prefixing. Repeated assumptions can use the first equal occurrence. An external global theorem stub remains an assumption for the final splice and is mapped to its actual earlier global proof.

For MP the code constructs H(A->B)->(H(A)->H(B)) by induction along the common prefix. Its invariant is an ordinary proof of U->(V->W). The next prefix h first gives (h->U)->(h->(V->W)), then S composes this with (h->(V->W))->((h->V)->(h->W)). Each stage adds a fixed number of K/S/MP rows while reusing the previous root. No nested discharge of the whole prior packet occurs.

For r local rows the conservative emitted-row bound is O((r+1)(k+1)); the number of distinct requested hypothesis projections is at most r. Reused final projections are copied to a final row with identity and MP, preserving the caller's endpoint convention. Formula DAG nodes and reference fields have polynomial overhead. This removes the former exponential factor in the length of the positive body mask. Backdoor case splitting still has c^b cost.

## Reachable finite frames

The phase copies and validates its input dictionary, enforces paid implication-child and universal-body closure, and adds only genuine guarded V seeds. Every query and every restart spends from one fixed query counter. The counter is never reset after a learned clause.

Within a pass, a model's true paid x-boxes determine the required bodies for each false x-box. A successful successor query adds its recovered model to the worklist. The Python list iteration includes appended worlds. The code deduplicates complete paid bit vectors. If no successor exists, it prints the genuine conditional body implication, applies GEN/QK, adds its new Horn clause and discards the old worklist. No stale model or edge is retained after changing the seeds.

A completed worklist therefore gives the same paid-box semantics as the exhaustive modal phase, including all late-discovered worlds. A query-cap return supplies neither a proof nor a completed frame. An optional theorem query constrains only the first world to falsify the goal, which is the right convention; its successors need only satisfy the common seeds.

Positive proof generation uses simultaneous deduction for both the conditioned implication and the box lift. Proof-only quantified suffixes are not additional paid assumptions. The unchanged ordinary Horn checker validates successful outputs.

## A genuine preassigned polynomial budget

The source paper's counting argument is sound. Suppose T_x bounds possible positive masks of paid x-boxes in models of the initial seeds. Every later model still satisfies those seeds. Put L=sum_x k_x T_x and K=sum_x k_x.

There are at most L potential learned-clause keys (x,I,q). Each learned clause was absent and is false at its triggering world, so it is genuinely new. Thus there are at most L learning restarts.

During a fixed restart, deterministic model recovery returns one output per key. There are at most L successor outputs plus the initial world. Each world makes at most K successor queries. Therefore

    (L+1) * (1+K*(L+1))

bounds all queries, including the last pass. This is a sufficient bound stated before execution, not an inference from observing a short run.

A cover by a fixed number w of genuine implication chains gives T_x <= (k_x+1)^w. A true bit cannot be followed by a false bit along an increasing implication chain. Overlap among chains does not invalidate this upper bound. The runtime does not enumerate all Boolean assignments to prove the count; B can use supplied polynomial mask lists or chain cut indices. With polynomial input size and logarithmic backdoor, the bounded run and its literal history have polynomial size.

There is still no proof that a unary-generated dictionary meeting these conditions covers the needed UI/V heads of an arbitrary ordinary-Q refutation.

## Independent execution

The portable checker check_lazy_modal_independent.py passed21 simultaneous-deduction cases with55304 original rows, including duplicate contexts, external global theorem stubs and cached final projections. It rejected a referenced local GEN in the simultaneous branch.

Fifteen budget cases used4,17 and41 boxes with one common binder. Every run respected the supplied cap; the41-box dictionary completed with42 queries and one world. The genuine quantified equality-transitivity proof used3 queries,1 learned clause and17608 original rows. Every smaller query cap returned exhaustion. lazy-modal-independent.json records the exact source hash.

## Frame limitations checked

FINITE-FRAME-LIMITS.md correctly gives four genuine Q theorems excluding a one-world identity interpretation of universal quantification. For A(y)=(y=0), the theorem pairs A(0), not A(S0), and the two UI instances for A and not A force incompatible values of A(y) if every universal equals its body. This is a limitation of that auxiliary interpretation.

For any fixed W-world frame, W+1 numeral-existence theorems together with their pairwise disjointness require W+1 distinct successors. Thus a fixed finite frame cannot validate all Q theorems. This does not exclude polynomially growing frames for polynomially supplied corpora.

The open-open positive edge in the fully paid successor-not-zero body also genuinely defeats an all-closed backdoor for that payment convention. Repricing a theorem as a genuine implication spine can change that graph. No arbitrary existential instance may be substituted without a proof.

The source still prints ordinary syntactic proofs on success. It neither changes Con(Q) nor replaces literal histories by compressed computations.
