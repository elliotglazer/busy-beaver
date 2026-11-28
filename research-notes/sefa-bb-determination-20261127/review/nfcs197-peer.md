# Peer review of the NFCS197 object implication

The lower implication passes at paper level, conditional on the two named comparisons in the privately supplied manuscript v15 and on the affirmative 197 enumeration. I checked the following interfaces in the local source packets. I did not reconstruct the manuscript's finite-control proofs, replay the machine’s physical enumeration independently, or check a composite MAC derivation in a kernel.

## Numerical predicate

The checker D(p,3) in ENUMERATION.md represents exactly Unshifted198.Deriv goal from Unshifted198Core.lean in the 198 packet. A row node includes u≤a and list membership. At b=0 both of the last two slots equal row4 a b. Modus ponens takes a major imp x y and a minor x to y. The observer uses goal 3. The checker allows arbitrary internally finite proof trees. Its implication to a literal halt thus supplies precisely the nonderivability hypothesis by contraposition.

Unshifted198Ground.lean gives the concrete internal construction. Separate the codes of finite assumption lists from which goal has a finite numerical derivation. Relative to that one set run Lindenbaum.stage, testing at each step whether adding the candidate still excludes goal. Every finite proof from the union belongs to a bounded stage. The source's rejection, explosion and implication lemmas give a Boolean valuation, and valuation_evaluate gives its structural evaluator. These steps require arithmetic comprehension and finite induction in the chosen omega. The set of theorems under detachment alone would not give the implication truth clause. Unshifted198Exact.lean then gives the direction separated_of_nonderiv of nonderiv_iff_separated. The quotient and finite choices use number-coded representatives throughout.

## Carrier and schema

In the 199 packet's calibration/NFCS_Calibration.zip the functions in ArbitraryBooleanFNF.lean implement evaluation and bracket abstraction by recursion on finite trees. FnBool.lean 625–647 builds the representation of a formula with its typing derivation, including the binder case. The finite environment can be a numerical list relative to the chart's least representatives. Its extension under a binder uses the new coordinate and shifts the old coordinates. Comparison of denotations quantifies over the same coded chart. Within MAC, powersets bound sets of pairs of formula/valuation codes, and bounded Separation and induction construct cumulative satisfaction to any internally supplied depth. Construction of their union uses a bounded quantifier over the powerset. This gives one satisfaction relation for the small structure and verifies the recursion even on internally nonstandard proof inputs. The model's own natural numbers do not enter the outer proof checker.

A0Models.lean defines CantorianSets by quantifying over every isSet X admitting a represented bijection with its singleton image. There is no well-orderability premise. Its to_a0_model constructs full CS on the FunctionCut carrier. DedekindNaturals.naturals_dedekind supplies a set graph for a proper self-injection on the model's finite cardinals. Ordinary NFU proofs use isSet, weak extensionality and the uniformly verified stratified comprehension scheme. Induction on such a proof in the coded structure gives Con(A0) on the MAC omega.

## Interpretation and comparison

MHInterpretsMAC.lean 489–507 defines mhInterpretsMAC using constructible sets, composes it with nfInterpretsMH in nfInterpretsMAC, and proves nf_provable_translate_of_mac for each MAC theorem. Applying it to the single MAC implication transports proof codes and machine histories to the identical interpreted von Neumann omega in NF and its extension T. There is no Frege-omega absoluteness premise.

The v15 comparison needed on that omega is Con(A0) → Con(T), where T is pure NF plus unrestricted CS. Proposition choiceless-nfua-pra gives the direction through the finite Mahlo scheme, and the third row of Theorem atomless-six gives the direction from that scheme to T. The separate v15 manuscript review records the statements, version identifiers and the outstanding independent verification of the finite-control results. A fixed proof in PRA transports through PA to MAC. No uniform SEFA implementation of the manuscript proof transformations is required for this object direction.

[Object argument](../nfcs/OBJECT-BRIDGE.md) · [Enumeration](../nfcs/ENUMERATION.md) · [Manuscript review](../nfcs/v15-companion-review.md)
