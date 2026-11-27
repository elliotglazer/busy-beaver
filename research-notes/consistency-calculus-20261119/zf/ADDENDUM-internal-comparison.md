# Ordinary Con(ZF): exact status and a constructive route

This eight-minute source pass changes the diagnosis in an important way. The public package does not exhibit the requested PA-internal iff as its endpoint, but its model construction is much closer to an ordinary first-order interpretation than an external well-founded-part argument would be. **No intrinsic obstruction to a PA-internal comparison was found.** The missing work is a uniform syntax/proof translation, not an identified need for stronger consistency assumptions or additional machine states.

All source citations below are pinned to jamesyc/BusyBeaver commit8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0, under ZF207/ProofSources/. Locally inspected files are in baseline/ProofSources/ and their hashes are recorded in internal-comparison-pins.json.

## What is actually proved in the inspected endpoints

- Machine207Refutation.lean, `literal207_halts_iff_C207_refutation`: external literal halting iff the exact numeric C calculus refutes. Its comment explicitly declines to identify this with ZF inconsistency.
- Halting/Calibration.lean, `pa_not_halt_con`: PA proves nonhalting implies consistency of the auxiliary arithmetic theory `theoryT`, given the fixed template facts and marker theorem. These facts are supplied elsewhere in the package.
- Halting/Absorb.lean, `U_kaxS` and `absorb`: ordinary ZF theorems read in arithmetic are absorbed by U and then T. The proof uses `SetTheory.complete` and model semantics.
- FoundationReverseCalibration.lean, `exact_reverse_calibration`: a C refutation yields an ordinary source-ZF refutation. The source explicitly describes this as extensional proof existence, not an extracted executable or PA-internal proof-code compiler.

These statements support the published independence result. They do not, on their own, constitute PA |- Con(C) <-> Con(ZF). An ordinary arithmetic proof-code translator must work also for internally finite, nonstandard proof codes in arbitrary PA models.

## The well-founded-part step is first-order definable

GateModel/WellFounded.lean defines:

`IsTransSet(T) := forall y in T, forall z in y, z in T`.

`IsWFdSet(T) := forall S, (S subset T) -> (S nonempty) -> exists m in S, forall z in S, z notin m`.

`IsWF(x) := exists T, x in T and IsTransSet(T) and IsWFdSet(T)`.

It then proves `IsWF.definable` and uses this predicate as the domain of `wfInterp`. This is internal set-theoretic well-foundedness, quantified over subsets represented in the model. It is not external accessibility, not quantification over every external subset, and not extraction of an externally well-founded submodel. That distinction removes a potential obstruction to arithmetic formalization.

The other interpretation layers are also explicitly first-order definable:

- GateModel/CodeBridge.lean: membership-indiscernibility is the fixed formula comparing incoming and outgoing membership; its quotient is NQ.
- GateModel/Bisim.lean: `Eqv(e,x,y)` is equality or existence of a represented bisimulation set B relating x,y. Bisim is an ordinary first-order formula involving represented pairs.
- GateModel/Quotient.lean: `QMem(e,x,y) := exists z in y, e in z and Eqv(e,x,z)`.
- GateModel/QModel.lean: `qInterp` has domain e in x, equality Eqv and membership QMem.
- GateModel/Interp.lean: `pullback` recursively proves definability for every formula.
- GateModel/ZFModel.lean: the composed interpreted domain satisfies each fixed ZF axiom and the Separation/Replacement schemes, using the uniform pullback operation.

The noncomputable choice of representatives used in semantic maps does not by itself prevent a proof translator. Representatives can be replaced by variables satisfying the definable domain/equivalence conditions; the syntactic translation never needs to compute a representative of an arbitrary model element.

## Concrete refutation-compiler route

Let G be an ordinary first-order gate theory whose axiom schema is the universally closed pointed-hull statement for every formula R with parameters. Keep G separate from the numeric calculus C and from the Craig-padded U.

### Ordinary ZF refutation to C refutation

1. Fix explicit formulas for the composite interpretation's domain D_e, equality E_e and membership M_e. They are obtained by composing the indiscernibility, marked-bisimulation quotient and internal-IsWF formulas above. Pulling a formula through one layer is structural recursion: replace atoms by these fixed templates and restrict each quantifier to the interpreted domain. Parameters remain ordinary free variables; the empty marker e is tracked explicitly.
2. Produce fixed first-order proof templates for equality congruence, nonempty domain, the marker's existence, and each fixed ZF axiom. GateModel/Axioms, QModel and WellFounded give the mathematical proofs to translate.
3. For each Separation instance phi, structurally compute its pullback phi^J and instantiate the single separation proof recipe. For each Replacement instance, do the same with the translated binary relation, preserving its parameter list and functionality premise. The relevant mathematical recipes are WFPart.exists_sep, WFPart.exists_repl, q_pullback_pred and q_pullback_rel, together with the gate-level selection/image arguments.
4. Induct on the ordinary first-order proof, using the generic interpretation proof templates. A refutation becomes a G-refutation with marker assumptions, which are discharged using the empty-marker existence theorem.
5. Translate G proofs into C. The public Halting/GateC and Internal/Tait developments already contain substantial label-renaming, padding, binder and gate-instance machinery. Their uniform code-level versions, rather than model-by-model completeness witnesses, must be used. Equivalently translate G to U and consume the existing internal U-to-C proof translator.
6. Compose with the existing C-refutation-to-command-word and literal-trace compiler.

If steps2 and3 are supplied as explicit finite schematic derivations, every operation in this route is a finite structural substitution/concatenation recursion. PA can prove its totality and correctness by induction on formula and proof codes. This gives the missing direction not Con(ZF) -> H207 without changing the machine.

### C refutation to ordinary ZF refutation

1. Translate numeric formulas to ordinary labelled first-order formulas, respecting the special truth/falsity convention and guards.
2. Supply fixed proof templates for C's logical heads, MP and generalization.
3. Replace every gate axiom by a ZF proof of the pointed-hull theorem for that axiom's decoded relation. ScottHull.lean gives the mathematical construction: least-rank nonempty fibers, Power Set/Replacement closure at each stage, and the omega-union. Formula-dependent uses of Separation and Replacement must be generated by substitution into a fixed derivation recipe.
4. Translate the final designated contradiction to ordinary falsity.

The existing FoundationGateSemantics/FoundationCalibrationBridge/FoundationReverseCalibration route establishes proof existence, but `foundation_positive_proof` uses `SetTheory.complete`. It does not expose this uniform Scott-hull proof recipe. That is the exact point requiring replacement or a weak-metatheory conservation argument.

## Alternative coded-model route

There is a plausible way to avoid writing every first-order proof by hand. Work with countable Henkin models coded together with satisfaction relations. Construct the definable quotients using least numerical representatives, and define the internal-IsWF domain by evaluation of its fixed formula. Formula pullbacks are recursive, so the new satisfaction relation is computed from the old one. This avoids an external well-foundedness oracle.

A safe target for this route is ACA0, which supplies arithmetical comprehension for coded domains, quotient representatives and formula translations and is conservative over PA for arithmetic sentences. A complete ACA0 proof of both model transformations would therefore yield the requested arithmetic comparison in PA. This avoids prematurely claiming that every relative-satisfaction induction already fits WKL0. The implication Con(C)->Con(ZF) can equivalently be written in the Pi02 form forall p exists q [not ProofZF(p,bottom) or ProofC(q,bottom)]. Standard WKL0/PRA conservation may lower the base further if the complete construction can be carried out in WKL0 itself.

This is a route, not a completed result of this packet: the exact coded-model construction, its comprehension/induction bounds, and the C-versus-G completeness step have not all been written and audited. In particular, citing completeness in Lean's metatheory does not automatically supply the ACA0 or WKL0 formalization. References supporting the general metatheorems are Simpson's reverse-mathematics exposition at https://logic.math.psu.edu/seminar/980324-2/ and the detailed conservativity account in Hirschfeldt's *Slicing the Truth*, https://math.uchicago.edu/~drh/Papers/Papers/rm.pdf. They do not certify this specific application.

## Assessment

The source-level evidence supports a concrete, conventional route to ordinary internal equivalence. The claim should therefore remain **unfinished but structurally supported**, not be described as impossible or as requiring genuine external well-foundedness. The current nonuniform interface is the use of semantic completeness to obtain proof witnesses separately for arbitrary formula-dependent instances. The explicit definable interpretation and the uniform-looking Separation/Replacement recipes are exactly what would let us replace that interface.

This packet has not produced or independently checked all the finite proof templates. It therefore does not promote ZF207 to the user's requested internal-equivalence standard. No new state count follows from this analysis.

## Clarification of the point-free experiment

The semantic claim that a closed formula translates to I requires total pair formation: for every quantified object a and every environment tail e in the intended carrier, an environment representing <a,e> exists. Fst and Snd must be functional with the expected values on those pairs; Snd's extensions must range over exactly the quantified objects. Atomic projections must be evaluated only on environments long enough for their free variables. Under these conditions, the inductive proof in REPORT.md applies.

The finite checker deliberately uses a disjoint value/environment test carrier and bounded environment length. It lacks total pairing over its whole carrier. Its96 comparisons are only between ordinary finite-domain truth and the translated relation at the empty environment, with enough extension depth for each test. It does not test global closed-formula equality to I on that finite carrier. The independent normalization checks do compare entire relations, since the normalization identities are universally valid Boolean/relation identities.
