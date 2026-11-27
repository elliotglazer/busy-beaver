# Limits of finite frames for the Q search

27 November 2026. The actual object language has falsity, implication, equality and universal quantification. Write ¬A for A→F and ∃y A for ¬∀y¬A. A frame interprets ∀y at a world by universal quantification over its successors for the label y. A frame certificate from MODAL-FRAME-COVERAGE.md agrees with its paid gates and validates QK and GEN. Particular UI, V and arithmetic instances still need coverage.

## Four ordinary Q theorems exclude the one-world identity interpretation

Let A(y) be y=0, with y a variable. Consider A(0), ¬A(S0), (∀y A(y))→A(S0), and (∀y ¬A(y))→¬A(0). The first follows from equality reflexivity by variable instantiation at 0. The second instantiates Robinson’s successor-not-zero axiom at 0. The other two are legal UI instances with closed terms. In lazy_modal_checks.py the original 49-rule chart derives all four heads in a 130-row chart.

Suppose every universal has the value of its body and implication has its ordinary Boolean value. The first UI and ¬A(S0) imply that A(y) is false. The second UI and A(0) imply that A(y) is true. All eight valuations of the three equality atoms fail. This only rules out the one-world interpretation that assigns ∀y B the truth value of B. A general frame can give y several successors.

## Any finite frame misses ordinary Q theorems

Fix a nonempty frame with W worlds and one world v. For i from 0 through W let E_i(y) denote y=S^i0. Ordinary Q proves each ∃y E_i(y) by equality reflexivity and existential introduction with the numeral as witness. For each i<j it proves ∀y(E_i(y)→¬E_j(y)). Equality symmetry and transitivity reduce simultaneous E_i and E_j to equality of different numerals. Repeated successor injectivity followed by successor-not-zero proves that equality impossible. Generalization then closes y.

If all those theorems are true at v, its y-successors must realize W+1 different E_i. The universally quantified pairwise implications make the realizing successors pairwise distinct. A W-world frame cannot supply them. The argument works with an arbitrary accessibility relation for y. It concerns one fixed finite frame required to handle all those instances simultaneously. The number of worlds in a unary phase may grow with the supplied corpus. No lower bound on a blank deterministic machine or on every refutation-search approach follows.

## The closed-backdoor condition can already fail on a fixed axiom

Full Boolean payment of Robinson’s universally quantified successor-not-zero formula includes the open implication i=(Sx=0→F) and its open equality antecedent a=(Sx=0). The actual implication-gate clause i∨a has two positive open gates. Every vertex cover of the graph of co-positive gate pairs meets this edge. Thus no backdoor consisting entirely of closed formulas covers this corpus under that payment convention. Pricing the original theorem by a proved implication spine can change the Boolean graph. Instantiating a leading universal of a theorem by genuine UI is also legitimate. Replacing an existential assertion by its instance at an arbitrary free variable would require a separate proof and generally fails.

For a corpus whose backdoor formulas are all closed, signed branch assumptions permit conditional generalization through V and QK. If each paid universal and body is active and the actual reflexive UI Q_x A→A is seeded, a Horn least model in a surviving branch can under suitable closure give a one-world identity certificate. The four genuine heads above delimit the applicability of that conditional construction. The exact source search keeps the finite-frame and identity conditions outside its ordinary Q proof checker.
