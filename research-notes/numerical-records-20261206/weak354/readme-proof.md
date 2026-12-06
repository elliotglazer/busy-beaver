# A 443-state weakly compact cardinal candidate

The current candidate uses 354 states. It combines a shorter first-order axiom with a SAT-optimized decoder quotient. The intermediate 360-state paper gives the interpretation in the constructible universe that lets these machines omit Choice. The 443-state alternative below emits Choice directly. [354-state table and proof](wc354-proof.md) · [360-state interpretation](wc360-proof.md).

The binary table has 443 working states, initial state 0 and terminal state 443. Its only halting arm reads 1 at state 156. Its SHA-256 is `d8f26a68105f0f6a49074b0990d895de92b1432767372970fa2214a21a1a74e1`. The build receipt records 489 native operations, 530 checked decoder configurations and 127 matched startup frames. The inherited donor is [Chang's Berkeley register machine](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451). No fresh kernel proof or independent review of this table is claimed.

## The sentence

The new source emits Choice together with the following sentence in the language of membership. There exist sets I and K such that

1. K belongs to I. Each member of I is a member of some other member of I.
2. K is nonempty. Each two distinct members of K are comparable by membership.
3. Write E(F,x,y,c) if some member of F contains x, y and c. Suppose F is any set such that for every x,y in K with x in y, E(F,x,y,c) holds for some c in I. Then there are a single c in I and a set H satisfying both clauses below.
   - For every x in K some y in H belongs to K and contains x.
   - For every x,y in H with x in y, E(F,x,y,c) holds.

H may contain other objects. Replacing it by H intersect K preserves both clauses and produces a strictly cofinal homogeneous subset of K.

The Choice clause asks, for every family, for a binary relation f such that every nonempty family member x contains a unique u with the Kuratowski pair (x,u) in f. Separation discards all other pairs. This is equivalent in ZF to the usual choice function axiom. The value macro is used only here. All atoms in clauses 1 to 3 use membership or equality. The source-name checker finds no free variable, shadowed binder or reflexive atom in the expanded source. Independent de Bruijn decoding checks the generated registers against that source. Builder and checks.

## Proof over ZFC

Write κ → (κ)²₂ for the two-color partition property on unordered pairs. An uncountable cardinal with that property is weakly compact. The standard characterization also yields κ → (κ)²_ω. For this last implication, use inaccessibility and the κ-tree property. For a countable coloring c, form the tree of initial segments of the functions α ↦ c({α,β}) on β, for β < κ. Level α has at most ω^|α| nodes, fewer than κ. A cofinal branch agrees arbitrarily far with such functions. Recursively pick βᵢ so its function agrees with the branch past all previous βⱼ. Then c({βⱼ,βᵢ}) is the branch value at βⱼ for j < i. By regularity, κ many chosen βⱼ have the same branch value. [Jech, Definition 9.8](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/09-combinatorial_set_theory.pdf) and [Theorem 9.26](https://euclid.colorado.edu/~monkd/jech.pdf).

Suppose first that κ is weakly compact. Choose K = κ. Take I to consist of K followed by its iterated singletons, one for each finite iteration. For a given covering F, color each pair x < y in K by the first member c of this countable list satisfying E(F,x,y,c). A homogeneous subset of size κ exists by the countable-color property. It is strictly cofinal and supplies H.

Conversely, suppose that I,K satisfy the displayed sentence. Membership on K is a strict wellorder. Comparability is explicit. If x belongs to y and y to z, comparability puts x in z, since either equality x=z or z in x would give a finite membership cycle. Foundation gives a least element of every nonempty subset. Take F to be the singleton containing K union I. Every increasing pair is covered using c=K. Clause 3 now gives strict cofinality, so the nonempty order K has no greatest member. Its cofinality μ is an infinite regular cardinal.

Choose distinct γₙ in I, starting with γ₀=K and continuing by γₙ in γₙ₊₁. Every γₙ lies outside K, by Foundation. Other members of I may belong to K. Fix an increasing cofinal sequence (aᵢ) for i < μ in K, and write π(x) for the least i with x ≤ aᵢ. Every cofinal subset of K has unbounded image under π.

For any coloring d of the distinct pairs of μ with countably many colors, extend it to repeated coordinates by color zero. Form F out of the triples {x,y,γₙ} for distinct x,y in K with n=d(π(x),π(y)). Every pair is covered. Apply clause 3; intersect H with K. Its cofinality ensures that this intersection has infinitely many distinct members. If the common tag c belonged to K, take two distinct members of H intersect K different from c. No triple of F contains all three distinct elements of K. Thus c lies outside K and must equal some γₙ. A triple containing two ordered vertices x,y and γₙ records precisely d(π(x),π(y))=n, since it has exactly two vertices from K. Consequently the unbounded set π[H intersect K] is homogeneous and has cardinality μ.

This gives μ → (μ)²_ω. For μ = ω the coloring of each pair by its smaller member contradicts that result. Thus μ is uncountable and μ → (μ)²₂, which proves that μ is weakly compact. The sentence and ordinary existence of a weakly compact cardinal therefore have fixed proofs of equivalence over ZFC.

## What follows about the literal machine

The physical compiler replaces the donor's one EXTRA block and preserves its Foundation output. The integer register program, guarded ZF axiom generation and contradiction test outside that block are inherited. The build checks its generated formula, the address words, physical actions in both directions at all reachable decoder contexts, every retained row of the physical quotient, and the permanent bootstrap frame. The numerical checks and the set-theoretic proof have different roles.

Let T be ordinary ZFC with a weakly compact cardinal, H₄₄₃ the literal halting sentence, and U₄₄₃ its negation. The following transfer uses the donor's existing paper arguments.

* EFA can print a T-refutation from a literal halting trace. Decode the finite trace with the new register certificate, recover the native contradiction book and replace each native rule by its ordinary proof template. For EXTRA use the fixed T-proofs of Choice, Foundation and the displayed sentence. Bounding the expanded formula trees by the numeric codes occurring in the trace gives the same fixed-height elementary printer bound as in the donor. [Donor printer](https://github.com/elliotglazer/busy-beaver/blob/c284f70945681f51bd42ba4b390acf6010967262/research-notes/efa-row-bounds-20261129/Berkeley.md).
* In T, U₄₄₃ excludes internally finite native contradiction books by the donor's command compiler. The coded sequent-to-native compiler and Henkin construction then produce a set model of the native theory. The donor's guarded ZF recovery yields ZF. The EXTRA block supplies Choice and the sentence above. Their fixed first-order consequences in this model include the ordinary weakly compact axiom. Thus T proves U₄₄₃ implies ordinary Con(T), with unrestricted cuts. Equivalent standard definitions of weak compactness can be exchanged by fixed proofs. [Donor model recovery](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic).
* These two implications give the usual paper deduction in EFA + Con(T) that no numeral n is T-provably equal to BB(443). Under ordinary consistency the first implication excludes a halt. From a purported T-proof of the bound, EFA appends a T-verification of the first n steps, giving a T-proof of U₄₄₃, then one of Con(T). Formalized second incompleteness rules that out. [Donor numerical argument](https://github.com/elliotglazer/busy-beaver/blob/c284f70945681f51bd42ba4b390acf6010967262/research-notes/efa-row-bounds-20261129/I0-independent-491.md).

The reverse construction uses the metamathematics available inside T. The stronger assertion that EFA proves H₄₄₃ equivalent to ordinary inconsistency of T remains open here. The 443 table and its transfers have not had an independent mathematical audit.

## Reproduction and discarded counts

Set `WC_VARIANT=intersection` to reproduce 443, then run `python -B lc-weakly-compact/build.py` and `python -B lc-weakly-compact/check.py` at the project root. The builder expects the pinned donor in the local visualization checkout or at `CHANG_REPO`. Its default is the 360-state construction.

The earlier 460-state two-color source accidentally bound its own palette variable inside a cardinality macro. A singleton satisfied the resulting partition sentence. Correcting the variable name gives 463 states for that presentation. The separate 443 construction uses no cardinality macro and excludes countable cofinality by the minimum coloring on natural numbers.
