# Ordinary Z from one parameterized power-bounded schema

The object theory Z here is first-order Zermelo set theory with Infinity, Foundation and full Separation with parameters. Choice and Replacement are absent. Consistency means the absence of an ordinary finite first-order proof of contradiction. All arguments in this note are syntactic interpretations or first-order arguments which give uniform translations of such proofs.

## One witness for comprehension and Extensionality

Write x ⊆ a for ∀t(t∈x → t∈a). In the equality-free membership presentation, Co(x,y) means x ⊆ y ∧ y ⊆ x. For every formula φ(x) with arbitrary parameters, including a itself, require that every a has a witness s such that

    U.  ∀x [x∈s → φ(x)].
    L.  ∀x [x⊆a → ((φ(x) ∨ (a∈s ∧ a⊆x)) → x∈s)].

The same s must also satisfy the Infinity condition specified below. The test a∈s in L transfers membership to any copy of the bounding set with the same elements.

Suppose Co(u,v) and u∈z. Instantiate the schema at a=u with φ(x) given by x∈z. Reflexivity of inclusion gives u∈s. Now v⊆u and u⊆v, so the second disjunct of L gives v∈s. Clause U gives v∈z. Interchange u and v for the converse. Co therefore respects membership on the left. Its definition supplies congruence on the right. First-order substitution extends this to every membership formula, and interpreting equality as Co gives an extensional quotient. Primitive numerical equality remains in the logical part of the proof search.

In that quotient use φ(x) = (x⊆a ∧ ψ(x)). Clauses U and L give exactly the set of all subsets of a satisfying ψ. This yields the empty set with a false filter, the full power set with a true filter, and full parameterized Separation on transitive bounds. If r is transitive, each member is a subset of r. The set P(r) is transitive, includes r as a subset, and contains r as an element. Thus a displayed fixed number of power sets suffices to bound finite tuples and graphs over any one such carrier.

## Smaller gate using strict inclusion

Add the following requirement to U and L for their common witness s.

    If a has no elements and ∀x φ(x), then
    ∀x∈s [x⊆s ∧ ∃y∈s (x⊆y ∧ ¬(y⊆x))].

In Z, when the condition holds, take s=ω. Its members are subsets of ω, each has a proper superset in ω, and the only subset of the empty bound is ∅, which belongs to ω. In all other cases separate the subsets of a satisfying φ from P(a). Ordinary Extensionality in Z proves L even for the second disjunct. These choices give uniform proofs in Z for every instance.

Conversely apply the schema to an empty a and true filter. Clause L gives a∈s, and the extra condition gives transitivity and absence of an inclusion-maximal member. The accompanying [finite-cardinal interpretation](FREGE-REVIEW.md) constructs a Peano system from that seed by taking cardinalities of its Kuratowski-finite subsets. A finite nonempty subset has an inclusion-maximal element, so the seed itself is outside that finite family. There is a fresh element for each successor construction. Build cumulative stages over tagged finite cardinals and obtain a definable interpretation of ordinary Z. The argument applies in our extensional quotient. Global extensionality there entails the local rigidity used in the review's unique-comprehension presentation.

For an explicit bound in the stage recursion, let r be transitive and contain the tags, N, the initial stage, the current graph g, and its last value D. A subset S of D belongs to P(r), its code (1,S) belongs to P³(r), and the next stage belongs to P⁴(r). The pair of the next index with the new stage belongs to P⁶(r). Separate the extended graph inside P⁶(r), getting an element of P⁷(r). The transitive set P⁸(r) contains every required object for the next induction step. At the initial step all these objects are bounded by fixed finite powers of the original transitive seed. The class of levels has a uniform first-order definition by existence of a graph. Replacement is unnecessary.

## Alternate gate yielding an ambient inductive set

Keep U and L. Define Succ(y,x) by ∀z [z∈x ↔ (z∈y ∨ Co(z,y))]. Use the condition

    If a has no elements, then
    ∀x [(φ(x) ∧ ∃y∈s Succ(y,x)) → x∈s].

For empty a, Z takes s to be the naturals satisfying φ, using Separation on ω. Each successor that passes φ is again in s, and U and L both hold. For other a use the exact filtered power set.

For the converse use an empty a=e and a true filter, obtaining e∈s by L. The successor clause only covers successors that exist. To construct them, use exact power comprehension at s to form

    G = {n ⊆ s | n∈s and ∀z∈n (z⊆s)}.

Then e∈G. Given n∈G, all z∈n and n itself are subsets of s. The filter z∈n ∨ z=n at bound s therefore yields a genuine successor b=n∪{n}. The clause gives b∈s. All elements of b belong to s, since n⊆s and n∈s. All elements of b are subsets of s by the defining condition of G and n⊆s. Hence b∈G. Thus G witnesses ordinary Infinity in the ambient quotient. The [power-bounded interpretation of Z](../z-diagonal-chang-20261127/POWER-BOUND-INTERPRETATION.md) applies directly.

## Proof systems and numerical labels

Both arguments translate ordinary formal refutations in both directions. The proof of each fixed axiom uses a fixed derivation with the displayed definitions. A Separation instance is handled by a uniform relativization of its input formula. Existential seed parameters are discharged from a refutation at the end. These primitive-recursive proof manipulations give a paper-level argument in PRA for equivalence of the *axiom theories'* ordinary consistency predicates.

For the numerical machine we use the seven implication heads, generalization and modus ponens from Chang's proof search. The new gate supplies equality and membership vacuity and equality symmetry, as in the [numerical calibration](../z-diagonal-chang-20261127/NUMERICAL-CALIBRATION.md). The symmetry projection supplies both directions of membership transport. The set formula uses raw membership with distinct argument names. The two matrix arguments are element 1 and bound 2. Its output name p+3 exceeds names occurring in p. Scratch binders can reuse a name in subformulas in which its previous value is no longer free. A separate formula oracle compares the emitted scopes and Boolean connectives with the displayed mathematical conditions. For a numerical matrix coding a formula with other free variables, those variables remain parameters. For small p the oracle tests every possible collision of the dynamic binder with a fixed template name. Above the fixed palette the binding pattern is constant.

In the reverse translation, relabel the ordinary Foundation binder family by the finite permutation (3 17 5)(4 10). It fixes 0,1,2, takes the five chosen ordinary labels 1,2,5,10,17 to 1,2,3,4,5, and sends the first three reserved labels to 17,10,6. Use the same permutation in all translated matrix, parameter and renaming operations. The numerical codes themselves keep the donor's coding conventions. Choose tautological matrix padding large enough that p+3 exceeds 17, every relevant canonical and parameter label and the template depth. The guarded axiom permits fresh h,d distinct from p for these instances. Close the free bound and parameters, using the donor's renaming argument for the closed formula around its distinguished matrix.

The reduction from a refutation to a blank-tape run still uses the inherited numerical proof search, arithmetic routines and their reachable-configuration invariants. The executable evidence checks the gate construction, the finite dispatch interfaces and the exported table. Those checks and the paper proof translations are the present evidence for the exact-machine calibration. An end-to-end formal proof of that calibration in PRA remains open.
