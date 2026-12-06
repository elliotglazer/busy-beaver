# A regressive-coloring axiom for a huge cardinal

The 414-state table tests a single additional sentence over the native ZF search. It conjoins maximal disjoint packing (Choice) with the following membership sentence. Its only existential parameters are two sets X and F. Call the members of F cells, and their members seeds.

* X is nonempty. Every seed is a subset of X and is not an element of X.
* Any two cells intersect. For each i in X, some cell consists of seeds all of which contain i.
* For each cell A and seed s in A there is a relation R such that each t in A has an R-value in s, and for each i in s every cell contains some t for which R(t,i) fails.
* For each cell A and relation R, if each t in A has an R-value in t, there are i in X and a cell B such that R(t,i) holds for every t in B.

The third condition will bound the critical point. The fourth is the regressive-coloring condition. The emitted relation R(t,i) says there is p in R containing both t and i. For the canonical code of a relation between seeds and X, put every doubleton {t,i} in R for the desired pairs. The two sorts are disjoint by the first condition; hence its relation on the specified sorts is exact, even when the relation is restricted to a single cell. Arbitrary input sets R define relations by the same test. Generated source · Axiom generator

## Recovering a normal ultrafilter

Let D be the union of F. Fineness and nonemptiness of X give a cell. Linkedness applied to the same cell twice makes each cell nonempty. Each s in A has at least two elements. For s empty no R can cover any t in the nonempty A. For a singleton s, the unique R-value would work on all of A, contrary to the third condition with that value and that very cell.

Fix i in X and a cell A₀ of seeds containing i. For each cell A contained in A₀ and each P ⊆ A, use Choice to color each seed in A outside P by i and each seed t in P by one member of t other than i. The graph is restricted to A. Every color belongs to the seed being colored, so the regressive condition gives a cell wholly contained in P or wholly contained in A minus P. For any cell C, apply this to P = C ∩ A. The second outcome would give a cell disjoint from C. Therefore some cell is contained in C ∩ A. First take A = A₀ to refine every cell into A₀, then take A to be an already refined cell. This gives directedness. Given any Y ⊆ D, the same binary test on A₀ decides Y. Consequently the upward closure U of F among subsets of D is a proper ultrafilter. The stated fine cells make U fine. The regressive condition applied to a graph restricted to a basis cell makes U normal in the sense that every seed-member-valued function on a U-large domain is constant on a U-large subset.

No seed can be finite. Otherwise choose a cell A containing it and for each t in A choose one of the promised R-values in the finite seed s. The ultrafilter selects a large fiber, which contains a cell. This contradicts the third condition. As seeds are subsets of X, choose distinct x₀,x₁,… in X.

U is countably complete. If a function f into ω has no large fiber, all tails of f are large. On the fine cell of seeds containing x₀ set

$$
g(t)=x_{\max\{m\le f(t):x_m\in t\}}.
$$

Normality makes this regressive g constant at some xₙ on a large set. Intersect that set with the fine cone at xₙ₊₁ and the large tail f(t)≥n+1. There the defining maximum exceeds n, a contradiction. This proves that every ω-valued map is constant modulo U, equivalently countable completeness.

## The critical point and closure

Form the well-founded ultrapower j:V→M. U cannot be principal since any seed in its principal cell would have a homogeneous fiber for every coloring of a large set. Equivalently, the third condition gives a nonconstant-mod-U map from a cell into s; hence j cannot fix every ordinal. Let γ be its critical point.

For any s in A choose a selector f:A→s for the relation in the third condition and extend it to D with an arbitrary value in s. It has no U-large fiber. If |s| < γ, enumerate s by an ordinal below γ and compose f with the inverse enumeration. An ultrapower by j fixes every ordinal below γ and hence every map into an ordinal below γ is constant modulo U. This contradicts the choice of f. Thus every seed has cardinality at least γ.

Fineness and normality give [id] = j“X. Indeed all j(i) belong to [id] by fineness, and each representative of an element of [id] is regressive on a large set and therefore constant there. In M, Łoś's theorem and the size bound on seeds give |[id]| ≥ j(γ). Put θ = |X| in V. Fix a bijection e:θ→X. M can compute j“θ as the inverse image of [id] under j(e): injectivity implies that this preimage consists precisely of the j(α) for α < θ. Its order type is θ. Its increasing enumeration is therefore a set in M and composes with j(e) to give in M an enumeration of [id] indexed by θ. In particular j(γ) ≤ θ.

Closure under θ-sequences follows by choosing representatives fᵢ for the desired sequence in M indexed by i in X and assigning to a seed t the function with domain t whose value at i is fᵢ(t). Its ultrapower value on j(i) is [fᵢ]. Reindex by the enumeration just constructed. Since j(γ) ≤ θ, M is closed under j(γ)-sequences. This is a huge embedding with critical point γ. The ordinary first-order witness is the set measure derived from j“j(γ), available by this closure. All these arguments have their customary first-order formulation for the definable ultrapower by the given set U. [Karagila, *Large cardinals*, Theorem 7.8](https://karagila.org/files/LC-2025.pdf)

Conversely take an ordinary huge measure on seeds of order type κ below λ=j(κ). Transport the measure along a bijection between λ and a family X of λ many distinct singletons. Use only seeds of size κ, so no seed belongs to X. Let F consist of the measure-one subsets of this set of seeds. F is linked and fine. Normality yields the last condition after choosing regressive outputs. For the third condition the measure ultrapower has critical point κ. Since κ ∈ j(κ) exceeds every fixed ordinal below κ, some function into κ represents κ and has no large fiber. Compose it with a bijection from κ onto the given seed s and restrict its graph to A. Every fiber misses some member of every cell. This proves the converse in ZFC.

The former order-type and new regressive-coloring axioms thus have fixed proofs from each other over ZF with maximal disjoint packing. This is ordinary AC by the transversal argument in [the setup](readme-proof.md). Neither direction uses an asserted choice-free preservation theorem.

## Removing the subset guard

The 411-state version requires only that seeds do not belong to X. They can initially contain elements outside X. For any choice function f on a cell A consider its graph of doubletons {t,f(t)} with t in A. For a proposed output i in X, a seed cannot itself be i. Thus an entry containing i must have f(t)=i. For a seed u on which that entry tests positive, u cannot equal i, so u=t. Consequently the graph's fibers at every i in X are exact, including when some values also occur outside X. The regressive clause only promises an output in X. The binary thinning proof and the proof of normality above therefore still work, even if the auxiliary second color on P or the value of a regressive map lies outside X.

In fact almost every seed is a subset of X. Otherwise take a cell A consisting of seeds t with t minus X nonempty, choose one such element for each t, and apply the regressive clause. All doubletons in the graph have both endpoints outside X, so there is no output i in X at all. For the argument that X is infinite one can now restrict to a cell of subsets of X, all of whose seeds are infinite by the capacity test. The remainder of the ultrapower argument is unchanged. The converse follows from the version with the explicit subset guard.

The legacy decoder's CaDiCaL run gave **411 states** and UNSAT at 410 on the same partial graph. The measured table has 822 binary transitions, 501 emitter operations, SHA-256 `98a2c653d9a6233ab59fe71720b44ed7d466cbcaf6f078b76545fd52242671bc`, and passes 493 decoder-context checks and all 127 startup frames. The EFA numerical specialization below applies at 411 by substituting this fixed source and certificate. [411 table](machine.tm) · Receipt · Actual SAT and UNSAT instances

## Decoder and SAT checks

The measured progression was 498 states for the bounded-tail ordinal formula, 496 after exact SAT merging of that decoder, 479 with linkedness and local binary refinement, 449 with the nonconstant-coloring test replacing order-type witnesses, 434 on an arbitrary two-sort carrier, 415 with only regressive homogeneity, then 414 after classical double-negation and contrapositive rewrites. The 414 window table has 828 rows, 514 emitter operations, decoder height 85, maximum zero-run seven and 507 verified decoder contexts. Its sole halt edge goes to the distinct terminal state. The quotient passes all 127 startup frame checks and reproduces the Foundation and changed axiom formulas. Two classical source rewrites are checked against the independently decoded binder representation. SHA-256 is `d46b8706947f75c25f166b93da6e77fe9c69f187f88cd5710206c9759a2eae8c`. 414 table · Physical receipt

For each partially specified decoder, iteratively rule out pairs of states with different constrained outputs or incompatible constrained successors. A SAT variable per surviving pair says whether to identify it. Clauses require transitivity and same-class successors on each common constrained arm; merging with the halt label is forbidden. A state saves one label exactly when it has an equivalent earlier state in the partial graph's numbering. A totalizer requires at least N−k savings for k states. From a satisfying assignment construct the quotient and check every constrained row against it. The physical runtime checker then reruns its startup comparison. SAT encoder

For instance, on the nontrivial 498-state baseline CaDiCaL 1.9.5 (via PySAT) returned SAT for 496 and UNSAT for 495 on that partial graph. On the 479 realization it returned SAT at 479 and UNSAT at 478. On the final window graph only one pair of 415 states survived the incompatibility test, and CaDiCaL identified that pair. The lower bound 414 for that fixed partial graph also follows by counting the possible identifications. These do not bound other graph layouts. First SAT run · Nontrivial 479-state SAT run · Final run

The [EFA numerical proof for 498](efa498-proof.md) specializes verbatim in the logical and numerical clauses with these changes: use the 414 literal and its finite decoder certificate, replace P by the maximal-packing and regressive-coloring conjunction, and insert the fixed two-way ZFC derivations above. The canonical false sentinel is sound under Foundation. Thus EFA extracts an ordinary T-refutation from a supplied 414 halt, T proves nonhalting implies Con(T), and EFA+Con(T) rules out a T-proof of BB(414)=n for every n. This is a paper specialization; the new literal table has no kernel-checked theorem.

To reproduce, generate the formulas with `tail.py`, set `HUGE_SAT_NAME=regressive-normal-window` and `HUGE_NORMAL=yes`, and run `python -B native.py CHANG_CHECKOUT window cached regressive`. The local PySAT import path is recorded in `sat_opt.py`.
