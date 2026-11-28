# A power-bounded comprehension scheme for Zermelo strength

November 27, 2026. Paper argument for a proposed proof-search theory. The metatheoretic target is equivalence with ordinary first-order consistency of Zermelo set theory with full Separation, Foundation and Infinity, without Choice or Replacement. No reflection or transitive-model assumption is a premise.

## The theory

Use ordinary classical logic with equality and membership. Retain Extensionality and ordinary Infinity. Infinity asserts that an inductive set exists. A set is inductive if it contains an empty set and for each member n contains a successor, a set whose members are exactly n and the members of n. Extensionality makes these objects unique whenever they exist.

The sole comprehension scheme, for every membership formula φ with arbitrary parameters, is

    ∀a ∀p⃗ ∃s ∀x [x∈s ↔ (x⊆a ∧ φ(x,p⃗))].                 (P)

Here x⊆a abbreviates ∀y(y∈x → y∈a). The binder s is fresh. The formula can contain unbounded quantifiers. There is no bound on the rank of the parameters in the filter. Call this theory U. Taking the filter to be true gives the full ambient power set of every set. Exactly the same theory is obtained if the emitter produces ∃s∀x[(x∈s → φ) ∧ (x⊆a → φ → x∈s)]: to recover (P), substitute the filter x⊆a ∧ ψ for φ. This substitution is allowed with a as a parameter. It saves one occurrence of the mask when the backend expands the biconditional. These are equivalent schemata; choosing a particular representation still requires measuring its machine cost.

Z proves every instance of (P) by Separation on the ordinary power set. The converse will interpret Z on a definable class. The ambient universe of U need not even admit a pair containing two arbitrarily specified objects.

## Finding the natural numbers without global Pairing or Union

Work in U and choose an inductive set i. Let Q(x) mean that every inductive set contains x. Apply (P) at i to form w consisting of the x⊆i with x∈i and Q(x). The empty set is in w. If x∈w, its successor is supplied by the inductivity of i, belongs to i, and is a subset of i. Every inductive set contains x and a successor of x, so contains that very successor. Thus w is inductive and lies inside every inductive set. This characterizes w uniquely.

For **any** formula θ with parameters, its subclass of w is a set: use (P) at i with the filter x∈w ∧ θ(x). The bound follows from the definition of w. Leastness now proves ordinary formula induction on w. In particular induction gives n⊆w for all n∈w, so w is transitive. It also gives internal well-foundedness of membership on w. In detail, a nonempty subset Y of w with no minimal member cannot contain 0. Inductively, if n and all its members are outside Y then n⁺ and all its members are outside Y, since the predecessors of n⁺ are exactly n and its members. This contradicts nonemptiness. The usual successor and ordinal order properties used for finite sequence indices follow by the same induction. This induction remains available when its formula quantifies over sets.

## A local supply of tuples and finite graphs

If r is transitive then r⊆P(r), r∈P(r), and P(r) is transitive. Every definable subclass of r is a set by (P) with filter z∈r ∧ θ, since all z∈r are subsets of r. In particular, for x,y∈r the unordered pair exists in P(r) and their Kuratowski ordered pair exists in P²(r). Here P² denotes two actual power sets. This is a local construction with a displayed common transitive bound.

For n∈w a tower witness is a set-coded function with domain the ordinals through n, with value w at zero and successor value P(t) when the preceding value is t. Its graph uses Kuratowski pairs. Functionhood and the successor clause are first-order assertions. Include in the induction assertion a transitive set r containing w, the last value and the whole graph as elements. At zero take sufficiently many fixed power sets of w. Suppose the last value is t and the witness is g. Then P(t)∈P²(r), since t⊆r. The next index n⁺ belongs to w and hence to r. The new ordered pair (n⁺,P(t)) lies in P⁴(r). Form g together with this single pair by Separation on the transitive set P⁴(r). The resulting graph is in P⁵(r). Taking P⁶(r) as the next transitive bound suffices. Appending the pair gives the required functional extension by the ordinary ordered-pair identities on these bounded carriers.

Apply the full formula induction on w proved above, to the assertion of existence of a graph and bound. It follows that each internal n has a witness. Two witnesses agree on their common indices by induction on w and the uniqueness of the power set. Their stages are transitive and increasing. This proof never collects all stages as a set and never assumes that objects from unrelated transitive carriers can be paired.

## The interpretation

Define H(x) by the existence of n∈w and a certified tower through n with x in its final stage. This is one first-order class definition. Because the stages are increasing and unique, any finite list of H-objects lies in one common transitive stage t. Membership and equality on H are inherited. The domain is transitive.

| Z axiom | Construction inside U |
|---|---|
| Extensionality, Empty Set, Infinity | Extensionality is absolute on the transitive domain. The empty set and all w-numbers belong to H. The set w itself belongs to P(w) and witnesses ordinary Infinity in H. |
| Pairing | For x,y∈t, {x,y} is a subset of t and is obtained by the local comprehension lemma. It lies in the next stage. |
| Union | For a∈t, every element of a member of a lies in t. Separate the elements z of t satisfying ∃y∈a(z∈y). The union belongs to P(t). |
| Power Set | For a∈t, any ambient subset of a lies in P(t), hence in H. The ambient set P(a) lies in P²(t) and has exactly the required members. |
| Full Separation | For a and parameters in H, relativize every quantifier of the input formula to the same fixed H. Separate from t the elements of a satisfying that relativization. The resulting subset is in P(t). This works for arbitrary first-order formulas. |
| Foundation | Every stage t is internally well-founded. This holds for w. For its successor P(t), take a nonempty set Y⊆P(t). If it meets t, a minimal element of Y∩t remains minimal in Y by transitivity. If it misses t, all members of every element of Y are in t, so any element of Y is minimal. This proves the step by induction on the stage. A nonempty a∈H is a subset of some such t, giving an H-member of a disjoint from a. |

The proof for the common stage of parameters uses the finite maximum of their indices. For translating an arbitrary Separation instance it even suffices to bound the set being separated: parameters can appear freely in the ambient full formula.

## Ordinary proof transport and machine status

Translate an ordinary Z proof by restricting its quantifiers to H and keeping equality and membership. Logical rules use the fixed proof that the interpreted domain is nonempty. Fixed object axioms have the proofs above. For every Separation instance insert its relativized formula in the one fixed proof template. The proof of the tower-existence lemma is a fixed U proof, with one instance of the derived induction principle for that fixed first-order assertion. It does not require a numerical tower evaluator in the arithmetic metatheory. In the opposite direction insert the fixed Z power-set/Separation derivation at each use of (P). On ordinary finite proof lists with explicit formula trees and shared line references these are primitive recursive syntactic maps, verified by ordinary primitive recursion on formula and proof codes in PRA. The witness i can be discharged from the fixed existence axiom; equivalently the domain can name the uniquely characterized least inductive w. The maps give a paper argument for PRA ⊢ Con(U) ↔ Con(Z). This note does not lower the certification of any compiled machine to EFA.

The theory is a frontend for proof search. Outputting a small code for (P) and simulating the resulting search on an actual binary table are additional obligations. In particular, the seven logical heads and the numerical falsity convention of Chang’s ZF192 calculus require their own verification for any transplantation. A formula-node count does not establish a machine-state count.

## Why the interpretation matters

Here is a counterexample to deriving arbitrary Pairing directly in U. In the external ordinary set universe write s(x)={x}, let 1 and 2 be the finite von Neumann ordinals, and put

    A = ω ∪ {sⁿ(1) : n∈ω},        B = ω ∪ {sⁿ(2) : n∈ω}.
    U(C) = ⋃_{n<ω} Pⁿ(C),         M = U(A) ∪ U(B).

A and B are transitive; P⁰(C)=C. The components are transitive and contain their own seed and ω. Neither contains the other seed. For instance s^{k+2}(1) does not lie in Pᵏ(B), by cancelling k singletons and observing that s²(1) is neither a von Neumann ordinal nor an iterate from 2. The argument with 1 and 2 interchanged uses the same observation. Thus A∉U(B) and B∉U(A). If {A,B} belonged to either component, transitivity would put both seeds there.

On the other hand every instance of (P) over M holds. If a is in one component then P(a) and every external subset of P(a) lie in finite higher stages of that component. This includes the subset defined by satisfaction over M, even for parameters from both components. Extensionality, Infinity and Foundation hold in M. The counterexample even supports the larger one-parameter mask P(a)∪⋃a. It explains why the argument above uses one directed tower over w rather than asserting that M itself satisfies Z. It gives no separation of consistency strengths.
