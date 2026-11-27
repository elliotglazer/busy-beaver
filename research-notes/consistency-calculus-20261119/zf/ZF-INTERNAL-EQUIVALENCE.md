# Ordinary ZF equivalence in the relaxed base ZF

This note addresses the user's new requirement, with ZF itself as the base theory. It does not claim the earlier PA-internal comparison. The machine optimization and its finite simulation certificate remain separate obligations.

Fix the ordinary recursively axiomatized first-order theory ZF with equality, the exact numeric calculus C enumerated by the pinned ZF207 source, and the ordinary first-order set-language theory U of Craig-padded C-theorems defined in Halting/Theories.lean. All cited sources are at jamesyc/BusyBeaver commit 8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0, under ZF207/ProofSources/.

The conventional claim is

    ZF proves Con(C) iff Con(ZF).

Combining this with the pinned source-search and physical simulation equivalence gives ZF proves H207 iff not Con(ZF). A modified machine receives the same conclusion only after its whole-run equivalence to H207 is established.

## From Con(C) to Con(ZF)

Do not apply ordinary first-order completeness directly to the custom numeric C calculus. Instead use the explicit intermediate theory U.

1. A U axiom is theta conjoined with a finite truth-padding whose integer parameter is a C-proof of the translated theta. Halting/Premise.D_craig proves that every such padded axiom has a C-proof at every variable offset. The generic first-order proof translator used by `(provRules).refutation` maps an ordinary U-refutation to a C-refutation. This is the exact translator called in the final lines of Halting/Premise.internal_halts. Hence Con(C) implies Con(U). Only this ordinary syntactic consequence is required here; the auxiliary arithmetic theory T is unnecessary.

2. ZF proves countable Henkin completeness for this countable language and theory. Construct the canonical Henkin extension by the least available formula/witness at each finite stage. The completed syntactic model and its satisfaction relation are sets. No axiom of choice is needed: the language is explicitly countable and representative choices may be taken at least natural codes.

3. Let W be this coded model of U. Halting/GateHull.gateHull_of_U proves the pointed-hull schema on the membership-indiscernibility quotient NQ(W). Its proof explicitly handles arbitrary finite parameter lists: bindParams moves them to bound slots, elimEq replaces equality by membership-indiscernibility, and hull_of_U supplies the corresponding gate instance. The quotient has ordinary equality. There is no restriction to parameter-free relations.

4. Halting/GateHull.empty_of_U supplies an empty object e in W. Its class is empty in NQ(W). GateModel/QModel and GateModel/ZFModel form the marked-bisimulation quotient Q(e), then its internally well-founded part WFPart(Q(e)). The pinned theorem GateModel/ZFModel.gate_interprets_zf states that this structure satisfies ordinary ZF, including Separation and Replacement for arbitrary definable predicates and parameters.

5. All three domains are sets inside ambient ZF. Quotient sets exist by Replacement/Separation. Internal well-foundedness is the first-order predicate IsWF from GateModel/WellFounded, not an external well-founded-part extraction. Satisfaction for the resulting set structure is defined by recursion on formula codes. Formula pullback is structural recursion, so the assertion that every ordinary coded Separation/Replacement instance holds follows by formula induction within ZF. Soundness for set-coded structures now yields Con(ZF).

No truth predicate for the ambient universe is used. The satisfaction relations concern W and its interpreted set domains. Finite choices of representatives in the semantic source can either be eliminated by relational quotient formulas or replaced by least representatives in the coded countable presentation.

## From Con(ZF) to Con(C)

ZF's countable Henkin theorem gives a coded model M of ordinary ZF. The Scott-hull construction proves every machine gate instance in M: for each decoded relation formula, choose minimal-rank nonempty fibers, use Power Set and Replacement for the successive closure stages, and take the omega union. This argument is uniform in the externally coded relation formula because satisfaction in the set M is available; its formula-dependent Separation and Replacement instances are included among the axioms M satisfies.

The logical C heads are valid under the code interpretation; modus ponens and generalization preserve validity. The designated refutation code is interpreted under the fixed empty-object assignment so that it is false. Induction on C proof lists therefore excludes a C-refutation. Pinned supporting files are FoundationGateSemantics, FoundationCalibrationBridge, FoundationReverseCalibration, Halting/Sound and Halting/Consistent. The source uses semantic completeness to return proof witnesses in some endpoints; unlike the prior PA requirement, ambient ZF can carry out this set-coded semantic argument directly.

## Scope of this proof

This is a conventional formalizability argument in ZF, supported by the named definitions and constructions. It supplies the missing base-theory choice and the exact C-to-ordinary-first-order interface through U. It is not a new Lean theorem or a kernel check. The source-calculus enumeration, bounded simulation lemmas and exact literal table still need to be composed with it. In particular, a decoder optimization checked only at an initial source frame does not suffice when a primitive revisits the decoder on a modified tape.
