# Ordinary consistency of the bounded K gate

Z is first-order Zermelo set theory with full Separation with parameters, Infinity and Foundation. The consistency statements in this note use ordinary finite first-order proofs. The proof has two interpretations. Neither direction assumes a transitive model of Z.

## A change to the witness test

Chang's pointed hull for R and the point (i,b) asks for a set C with the following properties.

1. R(i,b) implies b∈C.
2. Every z∈C has some predecessor p satisfying R(p,z).
3. For z∈C and u⊆z, if R(u,v) holds for some v, then R(u,w) holds for some w∈C.

In the third clause require the offered v to satisfy δ(u,v), meaning ∀t∈v (t∈u or t=u). Thus the enabled witnesses are subsets of u∪{u}. This formula makes sense even in a universe in which the set u∪{u} has yet to be constructed. The returned witness w only has to satisfy R(u,w). The starting point and predecessor clauses keep their original meaning. We use ordinary Extensionality along with this weaker collection schema. The numerical encoding of Extensionality and primitive equality is described below. The unrestricted pointed hull of the ZF machine implies this restricted collection clause on extensional sets.

## Interpreting the gate in Z

Work in Z. A presentation consists of a set D, a relation on D and a root in D. Edges go from a node to its members. Require every nonempty subset of D to contain a node with no child in that subset. Unreachable nodes are allowed. Two presentations are equal in the interpretation when there is a bisimulation relating their roots. A bisimulation is a subset of the product of their carriers satisfying both child-matching conditions at every related pair. A member is represented by the same graph with root moved to an immediate child, up to this equality.

Bisimilarity is an equivalence relation. Identity, converse and composition are obtained by Separation on products. For two fixed carriers, the union of all bisimulations is a relation formed by Separation on their product. If all children of two roots match up to bisimilarity in both directions, adjoining the root pair to that relation proves bisimilarity of the roots. This proves Extensionality of the interpretation. If a root were bisimilar to a child, its bisimilarity class in its own carrier would be a nonempty subset in which every node has a child in the class. Well-foundedness rules this out. In particular the donor's numerical falsity code, self-membership, is false at all assignments.

Given a presentation of b on D, fix W equal to the disjoint union of D and ω. Objects with a presentation on a subset of W form a bounded collection of codes: each code consists of a subset of W, a subset of W×W and a root in W. The initial graph admits a presentation there. Every fixed finite extension of a W-carrier embeds back into W by opening finitely many slots in its ω summand.

Suppose z has a W-presentation and u⊆z in the interpretation. Restrict the immediate children of the root of z to those representing members of u. This is one application of Separation, allowing all the quantifiers in the interpretation of membership. Put a fresh root above these selected children. It represents u by Extensionality. If δ(u,v), add a second root above the selected children representing members of v, and above the new root for u exactly when u∈v. This root represents v. The old graph stays well founded because edges out of the new nodes point down to earlier nodes. Both new objects therefore have W-presentations. The bound W is independent of u and v.

For the particular relation instance R, let J be the set of W-presentations whose roots are supported outputs, meaning that some interpreted p satisfies R(p,z). This is full Separation from the bounded code set with the given parameters. Take the disjoint union of the graphs indexed by J, with one new root pointing to every component root. The nodes and edges are subsets of fixed products with J and W. For well-foundedness, a nonempty test set that meets a component has a minimal node in its slice of that component. A test set meeting no component contains only the new root. This graph presents a set C of exactly the supported W-presentable outputs.

If R(i,b) then b belongs to C. Every member of C is supported. For the closure clause, an eligible v has a W-presentation by the two-root construction, and u supports it. Thus v itself belongs to C. Forming J uses all eligible presentations; choosing representatives, collecting ranks and invoking Replacement are unnecessary. All operations are given by fixed formulas and standard Z proofs with R substituted. This gives an interpretation for every instance even when the starting graph has high rank.

## Recovering ordinary Z

Work in the extensional quotient of the new theory. The empty relation gives an empty set e by the predecessor clause. For arbitrary a and φ, use the diagonal relation

    R(u,v) iff u=v and (v=a or (v⊆a and φ(v))).

Start at (a,a). The point clause puts a in C. Predecessor support restricts all its members to the displayed alternatives. For any u⊆a satisfying φ, the witness v=u is eligible. The only possible return is u itself. Hence C has exactly the members consisting of a and the φ-selected subsets of a. This is pointed power comprehension with arbitrary parameters. It gives {a} with the false filter and P(a) with the true filter.

Here ordinary successor existence needs a proof. If u is transitive, pointed comprehension at u with filter t∈u gives a set u⁺ consisting of u and its members. Each member of u is a subset of u. Write Good(t) for the following fixed formula.

* t is transitive and every member of t is transitive.
* For y=t and for each y∈t, y∉y and y is either empty or has a largest member m, in the sense that every element of y is m or belongs to m.

Good is inherited by members. If Good(u), the existing successor u⁺ is Good. In particular u⁺∈u would force u∈u by transitivity, and u⁺=u would likewise force u∈u. Hence u⁺∉u⁺. The largest member of u⁺ is u. If y is nonempty and Good, and m is a largest member, transitivity of y gives y=m⁺.

Take j={{e}}. The two singleton constructions exist by pointed comprehension. The object j is nontransitive since e∈{e} and e∉j. Instantiate the hull at (j,e) with

    R(u,v) iff (u=j and v=e) or (Good(u) and v is u⁺).

Then e∈C. Every member of C is Good by predecessor support and successor preservation. For z∈C the request u=z has eligible witness z⁺, and z differs from j. The sole return is z⁺. Thus C is inductive. If u∈z∈C and u is nonempty, take its largest member m. Then m⊆z, Good(m), m differs from j, and u=m⁺ is the unique return for this enabled request. This puts u in C. For empty u use e∈C. Hence C is transitive. If C∈C, then Good(C), which contradicts C∈C. The resulting C is a transitive self-omitting inductive set.

Pointed power comprehension together with this seed interprets ordinary Z. The [previous diagonal interpretation](../z-diagonal-chang-20261127/DIAGONAL-INTERPRETATION.md) constructs traces of definable subsets on transitive self-omitting carriers, their finite power towers and canonical representations of sets. The compulsory extra point in a comprehension is removed when reading a trace. The interpretation has ordinary Infinity, Foundation, Pairing, Union, Power Set and full relativized Separation.

These are first-order proof translations. The ordinary Z axioms have fixed translated derivations, and each Separation or relation instance is handled by syntactic substitution and relativization. Parameters for an existential witness can be discharged from the translated contradiction. This is the paper argument for equivalence of ordinary consistency predicates over PRA at the theory level.

## Numerical gate and its equality head

Let p be the numerical code of the relation matrix and let d,h be the two variable labels, both distinct from p on the guarded AX branch. Relative to Chang's source, the inner universal test on available witnesses changes from R(u,v) → returned to (R(u,v) and δ(u,v)) → returned. Some instruction words commute the two hypotheses. The binder p can be reused as the scratch variable t inside δ because that subformula does not refer to the hull C. The primitive equality atom in δ uses the same labels t,u. The point and support formulas are untouched. The seven ordinary implication heads, generalization, modus ponens and the guard exits are inherited.

Co(h,d) means that h and d have identical incoming members. Some variants emit its two inclusions separately. The factored equality head is (E(h,d) or Co(h,d)) → ∀p E(h,d), with the membership vacuity head unchanged. Here E is the donor's primitive numerical equality. The original equality vacuity follows by propositional weakening. The donor's backward membership transport proof takes a hull for a unary relation and uses only its point and predecessor-support implications. Its proof projects the predecessor from a conjunction and discards the remaining closure test, so the new restriction does not affect the derivation. This recovers the donor's ordinary equality logic without assuming the old unrestricted gate.

The factored head also supplies Co(h,d) → ∀p E(h,d). Eliminate the unused binder once ordinary equality logic is available. In the donor's EqLogic.specialize, take the substituted formula to be the very same E(h,d); the substitution implication is tautological and its vacuity was just recovered. A fresh allowed specialization label is available. Thus coextensionality implies primitive E. Primitive E gives transport in both directions for both arguments of membership, so interpreted equality agrees with coextensionality. This supplies ordinary Extensionality, and δ tests actual interpreted equality. An alternate emitter retains original equality vacuity and adds Co→E separately.

For h and d denoting different numerical labels, the matrix can carry arbitrary parameters as in Chang's padded relation translation. Its own numerical code p supplies the fresh hull binder. The donor's structural freshness convention for the zero code uses its tautological interpretation. For the reverse translation, use the existing binary matrix padding and fresh-label construction. The added fixed expressions need only h,d,p, and the outer comparison uses a vacuous test label. Atomic comparisons across the translated quotient can be converted using the preceding equality equivalence. No matrix is moved under an extra binder in δ.

When h=d numerically, rebinding either name shadows the same variable. Incoming subset comparisons in the closure become u⊆u and δ(v,v) holds. The relation becomes a unary predicate. If it holds of the point, take the singleton of that point as the hull; otherwise take the empty set. These presentations are available by adding a root. The scoped oracle checks this branch separately. On the upper side E is interpreted as bisimilarity and all logical heads hold. The corresponding lower interpretation uses the distinct-label instances.

The numerical proof search and arithmetic kernel are inherited from the ZF192 donor. The new finite checks cover the changed formula, literal straight-line program, native selector and return boundaries, preserved register-kernel rows, entire startup and the physical projection onto the released table. There is no end-to-end Lean or internally checked PRA theorem for this exact binary table. A formal derivation of the padded-instance translation and of the full ordinary proof-to-history correspondence would strengthen the current paper-level calibration.
