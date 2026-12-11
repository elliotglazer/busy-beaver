# A direct model bridge between the five rows and ordinary ZF

5 December 2026 UTC.

**Result.** In Lean, assuming propositional excluded middle, a refutation of ordinary first-order ZF exists exactly when O’Rear’s numerical proof predicate `ZFInconsistent` holds. Both directions through the five-row models are proved. Neither model is assumed externally well-founded or correct about arithmetic. The construction works without a choice of witnesses indexed by the original domain.

The bridge in [ZSetReverse.lean](ZSetReverse.lean) has the following type in its namespace.

```lean
Hier.ordinaryRefutation_iff_numerical
  (em : OrdinaryReview.EM) :
  ND Hier.ZFSentence [] .bot ↔ ZFInconsistent
```

Here `EM` is just ∀p : Prop, p ∨ ¬p. The theorem's axiom report contains only `propext` and `Quot.sound` beyond this explicit assumption. No assumption of consistency occurs. The exact numerical predicate belongs to the local Propositions (`Propositions.lean`). It uses the inductive numerical proof relation for the open self-membership formula. The [Five](Five.lean) bridge and [Review](Review.lean) ND completeness theorem are dependencies.

## Ordinary presentation

[ZSetOrdinary.lean](ZSetOrdinary.lean) defines the actual formulas, using the imported language of ⊥, equality, membership, implication and universal quantification, with the imported classical abbreviations. `ZFRow` has Extensionality, Empty Set, Pairing, exact Union, exact Power Set, Foundation, ordinary von Neumann Infinity, Separation and Replacement. Choice is absent. `ZFSentence` universally closes each row by quantifying through a strict upper bound on all names. Extra vacuous quantifiers are harmless. Proofs use the same 14 ND rules as the five rows.

For clarity, the Separation row is

    ∃b ∀i (i ∈ b ↔ (i ∈ a ∧ P)).

The Replacement row is

    (∀i (i ∈ a → ∃k ∀j (P ↔ j = k))) →
      ∃b ∀j (j ∈ b ↔ ∃i (i ∈ a ∧ P)).

Thus the antecedent asks for total unique outputs **on a**. P is arbitrary, may mention a and any additional parameters, and may reuse input or output names under its own binders. The displayed roles use distinct names. The newly introduced b and k must occur nowhere in P. The semantics is checked directly by `sepSat` and `repSat`. The reverse construction in [ZSetReverse.lean](ZSetReverse.lean) demonstrates the supply of instances by choosing auxiliary names above P and using the ordinary axioms under every assignment. It first restricts the domain to inputs having outputs by Separation, obtaining arbitrary definable partial images.

The main statements are [fiveModel_to_ordinaryModel](ZSetOrdinary.lean), [ordinaryModel_to_five](ZSetReverse.lean) and the [two refutation equivalences](ZSetReverse.lean). The forward model is a definable restriction of the given model. In reverse the given ordinary model itself validates the five rows.

## Definability and partial images

For a structure M, the relations `Un` and `Bin` require a literal formula and an assignment, with one or two distinguished varying slots. This keeps each use of comprehension or image formation within first-order syntax. [ZSetCore.lean](ZSetCore.lean) proves simultaneous renaming with freshly allocated bound names and allows arbitrary slot choices. Its `imageFive` moves the relation slots to 3 and 2 and all other names into a separate range. It explicitly intersects the input with v₀ to allow local functionality. The inner ∀v₁ of REP has no effect on this guard or the renamed relation. The literal binder order and its independence of the outer value for v₁ are checked in Review.

Partial identity gives Separation. [ZSetSets.lean](ZSetSets.lean) obtains the empty set, sharpens the weak union and power rows by Separation, and maps two distinct elements in the power set of the singleton of the empty set to arbitrary prescribed pair members. The image need only be defined on those two elements.

The `Ctx`, `Term` and `Form` lemmas build definability witnesses compositionally. Extending a context adds one bound name and allows its value to vary. Every such proof constructs existence of an ordinary formula with the stated semantics. Higher-order Lean notation for the set predicates therefore gives no additional comprehension principle.

## Foundation without ordinal recursion

Inside the five-row structure define W(x) by existence of a transitive set d containing x that is regular. Regularity of d says that every nonempty **internal set** q contained in d has an element with no member in q. W is transitive. For nonempty x in W any such d contains x as a subset, so regularity yields a minimal member of x.

The key [closure theorem](ZSetRegular.lean) puts any ambient set a entirely composed of W-elements into W.

1. Every x in a has a least transitive container L(x). Separate in one witness d the members common to every transitive container of x. The result is transitive, contains x, is unique by Extensionality and inherits regularity from d.
2. Replacement and union form D, the union of those least containers. It is transitive and a is contained in D.
3. D with a adjoined is a transitive container of a. To see regularity, let q be a nonempty subset. If q meets D, it meets some L(x). Separate q intersected with that L(x) and take a minimal element there. By transitivity of L(x) this element is minimal in q. Otherwise every element of q equals a, and no member of a lies in q because a is contained in D.

This proves closure using a unique partial image, even when the original regular containers were highly nonunique. There is no recursion over the structure’s ordinals.

## Infinity from a backward check on sets of pairs

Write 0 for the empty set, s(i) for the singleton and j(v) for v with itself adjoined. Take a set D containing 0 and closed under s, as supplied by the five-row INF. We need a j-closed set in W containing 0. A partial image suffices.

In [ZSetInfinity.lean](ZSetInfinity.lean), an entry (i,v) of G means membership of the Kuratowski pair. Pair injectivity is proved directly. A set G is good if every entry at 0 has value 0, and every entry (s(i),w) has an entry (i,u) in G with w=j(u). No other graph requirement is imposed. Write Value(i,v) when some good G contains (i,v). Define Key(i,v) to mean Value(i,v), W(v), and that every Value(i,u) has u=v. This relation is first-order definable and single-valued by definition.

* Key(0,0) holds. Use the singleton graph and the fact that 0 is outside the range of s.
* If Key(i,v), adjoin (s(i),j(v)) to one witnessing graph. Old entries retain all witnesses. The new entry passes its backward check by injectivity of s. Any rival value at s(i) in **any** good graph has a predecessor at i in that graph. By Key its predecessor is v, forcing the rival to equal j(v). Closure and transitivity give W(j(v)).
* Consequently the partial Key-image of D is j-closed and contains 0. Every member belongs to W, so the image itself belongs to W.

This handles even indices with no usable computation, because Key can be undefined there. It avoids proving that arbitrary witness graphs are total, acyclic or functional. It also avoids any use of induction on the structure's natural numbers.

In reverse [ZSetReverse.lean](ZSetReverse.lean) interchanges the index and output operations. Starting with any seed as value at 0, the same argument maps an ordinary inductive set partially to a singleton-closed set containing the seed. Ordinary successor is injective by Foundation applied to a pair, since equal successors at two distinct arguments would give mutual membership. No W guard is needed in this direction.

## Schemes on the restricted model

[ZSetInner.lean](ZSetInner.lean) proves the satisfaction lemma for ordinary formula relativization to any nonempty domain with a unary guard available at each variable name. Its generic `restrictImage` transfers all definable partial images to such a transitive domain closed under ambient sets of its elements. Relativize the relation and explicitly guard the output. Inputs are already in the domain by transitivity. Uniqueness in the restricted model then gives ambient uniqueness on the input set. The ambient image lies in the domain by closure. Partial identity again gives full Separation.

For W the unary guard comes from its fixed first-order definition and the renaming theorem. The restricted structure has genuine identity. Its other operations, Infinity and Foundation follow by transitivity, closure and the preceding constructions. Soundness and direct completeness for the exact ND rules yield the equivalence of refutations. See [INTERNAL.md](INTERNAL.md) for the comparison with a conventional proof predicate.

## Scope of the result

The model bridge and the equivalence of **Lean propositions** are fully checked. This is a semantic proof of proof existence. It does not extract a proof-to-proof compiler. There is no Lean formalization here of the statement that ordinary ZF itself proves the equivalence on its own coded syntax, or of Gödel's second theorem. The original application concerned a separate 169-state machine. See [Joint161.lean](Joint161.lean) for this application.

For the written internal use, these model arguments apply inside ordinary ZF using its set structures, code recursion and ordinary classical logic. The regularity and graph predicates are fixed first-order formulas. Their proofs use only fixed instances besides the variable Separation and Replacement transformations described above. Simultaneous renaming, relativization, closure, and the satisfaction laws recurse on the surrounding ZF's formulas, so the argument handles all codes in its ω even for externally nonstandard syntax. Regularity quantifies over sets of the original model. It does not assert external well-foundedness. No appeal to the soundness of the surrounding theory or to a truth predicate for its universe is involved. See the [coding excerpt](INTERNAL.md) and the [updated machine argument](../PROOF.md).
