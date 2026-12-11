# Ordinary Busy Beaver bounds over EFA

This index covers the 23 rows from EFA upward in [revision 12674](https://wiki.bbchallenge.org/w/index.php?title=Logical_independence&oldid=12674). Each unitalicized entry is a separate claim for **each** indicated theory $T$. With $k$ fixed as in the table the paper conclusion is

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
\forall b\ \neg\operatorname{Prov}_T(\ulcorner BB(k)=\dot b\urcorner).
$$

Here $\dot b$ means substitution of a numeral. Use ordinary finite proofs with cuts and the arithmetic and numeral conventions of the linked proofs. BB counts moves through first halt on the two-way blank binary tape. An exact value gives the upper bound used in the proof. Padding gives the same conclusion at each larger fixed state count. The result concerns proofs of **any numeral value**, including incorrect values. It requires no inference from consistency to arithmetic soundness. It makes no claim about beeping machines.

## Evidence for the ordinary bounds

| Theory | $k$ | Paper proof and any changed interface |
|---|---:|---|
| ZF + limit club Berkeley cardinal | 516 | [Limit clause](numerical-records-20261206/berkeley516/proto516-proof.md) and [choiceless argument](numerical-records-20261206/berkeley516/choiceless-proof.md) |
| ZF + Berkeley cardinal | 451 | [Berkeley argument](efa-row-bounds-20261129/Berkeley.md) |
| ZF + DC + Reinhardt cardinal | 336 | [Quotient and chain clause](contextual-287-336-339.md) |
| ZF + Reinhardt cardinal | 287 | [Quotient without the chain clause](contextual-287-336-339.md) |
| ZFC + I0 | 469 | [Proper-ultrapower formulation, ordinary DC in the intermediate theory](rank-embeddings-469-276.md#i0-at-469) |
| ZFC + I3 | 276 | [Prefix rewrite chain and guarded algebra](rank-embeddings-469-276.md#i3-at-276) |
| ZFC + huge cardinal | 411 | [Regressive presentation](numerical-records-20261206/huge411/regressive-proof.md) and [proof printer](numerical-records-20261206/huge411/efa498-proof.md) |
| ZFC + Woodin cardinal | 450 | [Decoder](numerical-records-20261206/woodin450/sat-proof.md), [cofinal formulation](numerical-records-20261206/woodin450/cofinal-proof.md) and [comparison](numerical-records-20261206/woodin450/wilson-proof.md) |
| ZFC + $0^\#$ | 339 | [Sharp and constructible embedding](contextual-287-336-339.md#339) |
| ZFC + subtle cardinal | 315 | [Factored formula](numerical-records-20261206/subtle315/factored-proof.md) and [one subtle cardinal](numerical-records-20261206/subtle315/foundation-free-proof.md) |
| ZFC + weakly compact cardinal | 354 | [Decoder and formula](numerical-records-20261206/weak354/wc354-proof.md) and [calibration](numerical-records-20261206/weak354/wc360-proof.md) |
| NF + Cantorian Sets / ZFC + separate $n$-Mahlo axioms | 181 | [Full CS](counting170-cs181.md#full-cs) and [finite Mahlo proof transformation](counting170-cs181.md#the-finite-mahlo-printer), [three reviews](finite-mahlo-181-review.md) and [NF manuscript audit](nf-manuscript-audit-181.md) |
| ZFC + Mahlo cardinal | 352 | [Decoder](numerical-records-20261206/mahlo352/sat352-proof.md) and [ordinary Mahlo comparison](numerical-records-20261206/mahlo352/audit358-proof.md) |
| ZF / ZFC / predicative NBG with global choice | 159 | [ZF159 and two extensions](December-11-bounds.md#zf159) |
| NF + AxCount | 170 | [Full Counting](counting170-cs181.md#full-counting) |
| Zermelo set theory | 219 | [Power-bounded schema](efa-row-bounds-20261129/Z219-Z2-245.md) |
| BZ / BZC / Mac / NF | 132 | [NF132 and the Mac transfer](December-11-bounds.md#nf132), [BZ and BZC](efa-row-bounds-20261129/BB159-four-theories.md#why-the-weaker-consistency-hypotheses-suffice) |
| Second-order arithmetic $Z_2$ | 245 | [Effective two-sorted theory](efa-row-bounds-20261129/Z219-Z2-245.md) |
| KP with Infinity | 350 | [Ordinary KP with full set induction](../machines/kp350/paper.tex) |
| PA | 141 | [PA141](December-11-bounds.md#pa141) |
| PRA / $I\Sigma_1$ / $\mathrm{RCA}_0$ / $\mathrm{WKL}_0$ | 235 | [235-state reduction](efa-row-bounds-20261129/PRA235.md) and [proof sizes and transfers](efa-row-bounds-20261129/PRA241-and-NBG192.md) |
| SEFA | 305 | [Tower axiom without a prescribed initial value](numerical-records-20261206/sefa305/readme-proof.md) |
| EFA | 187 | [Pointed adjunction and Visser’s interpretation](weak-bb-bounds-20261129/README.md) |

[Table hashes and finite replay](ordinary-tables-12674.md) identify the implementations. The proof links supply the unbounded arguments. Some proofs specialize earlier ones. The state count comes from the final machine, even where a link to a logical lemma retains an older count.

## How the proof obligations fit together

Use the [two proof transformations](December-11-bounds.md#the-two-proof-transformations). Usually EFA verifies a transformation from an observed halting history to an ordinary $T$-refutation. A second, fixed proof **inside** $T$ takes nonhalting to its own consistency. Given a proposed proof and value $b$, EFA either extracts a refutation from a halt through $b$, or prints the verification of the surviving prefix in $T$. The asserted upper bound then gives a proof of nonhalting there. Append the second proof and apply formalized second incompleteness. Only manipulation of the *text* of that second proof is required in EFA. At 187 the machine instead yields a proof of $\mathrm{Con}(Q)$ in EFA. Visser’s fixed interpretation converts such a proof into an EFA refutation as explained in the linked argument. This avoids any appeal to a reverse implication from $\mathrm{Con}(Q)$ to $\mathrm{Con}(\mathrm{EFA})$ in EFA.

For the fixed extra axioms at 516, 411, 450, 315, 354 and 352, use the final decoder's controller and the donor's unary instruction contracts. Walk the recorded history from the blank startup to each successive instruction boundary. A truncated continuing segment has no terminal transition. Each completed instruction uses at least one step, and its register lengths are bounded by the visited interval plus the fixed frame allowance. Store derivation references alongside the logical stack. A hit on detachment joins two proofs, a miss restores the default theorem and each extra axiom uses its own fixed derivation from the target axioms. Unfolding decreasing formula subcodes costs at most exponentially many nodes in the largest unary code, up to fixed template overhead. Copying earlier lines into a tree costs at most another exponential in the list size. These arrays, including the fixed formula translations, are elementary in the history length. For the converse use the source-specific internal comparison in the relevant paper. In particular no uniform construction of models, elementary embeddings or cardinals is being charged to EFA. For the Mahlo **scheme** at 181 the axiom index can vary, which is why it has its own argument.

## Extra hypotheses for the italicized entries

For Z at 170 add $\mathrm{Con}(\mathrm{NF}+\mathrm{AxCount})$ and use the [Counting argument](counting170-cs181.md#full-counting). For the other italicized entries at 132 add $\mathrm{Con}(\mathrm{NF})$. The following gives a common proof for all of those 132 entries, including the bounded-arithmetic row below EFA when using EFA as metatheory.

First EFA proves $\mathrm{Con}(\mathrm{NF})\to\mathrm{Con}(\mathrm{Mac})$. Use the [finite-fragment proof compiler](efa-row-bounds-20261129/BB159-four-theories.md#why-the-weaker-consistency-hypotheses-suffice) to reduce an arbitrary Mac refutation to the one fixed fragment there. Replace the final BZ interpretation in that argument by the [NF interpretation of Mac](sefa-bb-determination-20261127/nfcs/OBJECT-BRIDGE.md). Only the finitely many translated axioms of the fragment and fixed proofs for the logical interpretation are needed. NF's proof of Infinity and the interpretation need not preserve its own natural numbers for this direction. This gives a Mac numerical bound at 132 by the direct Mac result above.

It remains to carry each proposed proof of a numeral equality into Mac **preserving arithmetic**. Here Mac includes Choice. The following are ordinary proof translations.

* Interpret numbers on $\omega$ and second-order variables on $\mathcal P(\omega)$. Each translated two-sorted formula has bounded quantifiers with these sets as parameters. Graphs of the arithmetic operations are sets, using finite computation codes. Bounded Separation gives full comprehension, and the least omitted number proves induction. This covers $Z_2$ and the indicated subsystems, including weak König's lemma by successively taking the first child with arbitrarily long extensions. Encode a finite path as an integer and form the selected path by comprehension.
* PA, its indicated fragments, EFA and SEFA use the same numbers. PA proves totality of the coded tower by induction appending one further power of two. For PRA introduce the graphs of primitive recursive function descriptions by definition. For composition use intermediate values. For recursion use a coded finite sequence, proving existence by induction with one append and uniqueness by comparison on the common domain. Each constructor adds a fixed proof template with copies of the previously printed formulas. A description of length $l$ therefore uses at most exponentially many nodes in a polynomial in $l$ before proof-list expansion. The bounded-arithmetic axioms follow in PA using the same coding.
* For KP represent a set by a well-founded pointed relation on a subset of $\omega$, reading incoming neighbors as members. All relations, maps and candidate bisimulations range over fixed sets given by power sets of finite products. Well-foundedness says each nonempty subset has a minimal element. Use existence of a bisimulation relating the points as equality. Identity, converse and composition give equivalence, and joining the matching-child bisimulations and adding the root pair gives extensionality. The join may use the union of all such bisimulations. Membership uses equality to a child. Thus every relativized formula is bounded over fixed sets. For set induction pull failure back to the nodes of any representing relation, separate the failing subset and take a minimal node. For Separation retain the indicated children under a fresh root. For Union use grandchildren. A countable list of codes can be joined under a fresh root by disjoint copies using numerical pairing. A nonempty subset meeting a copy has a minimal point in that copy, and otherwise only the new root is possible. This gives Pairing and, by choosing a witness code for each child from the set of possible codes, Collection. Choice applies to a set of nonempty subsets of the code set, formed by bounded Separation. Infinity is witnessed by the predecessor relation for the finite ordinals under a new root. The ordinals below that root are the usual finite ordinals by induction, with the same successor and zero. Induction on the numerical recursions identifies the arithmetic operations. Equivalently encode finite computations in this same copy of $\omega$.

In every case the arithmetic identification gives the ordinary BB assertion on Mac's integers by a fixed proof for the chosen coding, with numeral substitution. Copying a numeral and proving its identification costs at most elementary size in its value. Quantifier relativization, equality congruence and separation templates are checked by bounded induction on the written proof. Each fixed interpretation adds at most a constant number of exponential size increases, including reference expansion. No iteration through the semantic ranks of coded well-founded relations is performed by EFA. Consequently any proposed numeral proof at 132 yields a forbidden Mac proof in EFA with the extra hypothesis. This transfer alone says nothing about replacing that extra hypothesis by the weaker theory's own consistency.

## Scope

These are paper deductions using the stated source simulations, interpretations and mathematical inputs. In particular the Mac, BZ and BZC results use the uniform finite-height construction, and the CS comparison uses the typed support and lowering arguments described in [the family audit](nf-family-20261130/family-audit.md). The finite Mahlo argument counts the levels for a restricted refutation rather than assuming all PRA transformations are elementary. The $n$-Mahlo entry means the scheme with one axiom for each standard finite order, not one uniform existence assertion or an unspecified single fixed order. No complete proof-assistant certification of this collection is claimed.
