# PA experiment, 19 November 2026

## Result

The PA191 target remains open. The smallest accepted machine remains PA196, with 196 working states. Root review now accepts the ordinary PA-internal biconditional at the conventional paper-proof level, relative to the pinned compiler contracts; no new kernel verification is claimed. An exact source-layout experiment produced and checked a larger, 205-state table. A concrete variable-free predicate induction row was compiled to a register emitter, but its full logical basis and literal-machine allocation are not complete. Its 79 source DAG nodes are not a 79-state machine.

All earlier research and frozen files were read-only. No Lean/Lake, remote computation, proof-certificate replay, publication or unbounded machine run occurred.

## Concrete variable-free proposal

Use ground terms denoting predicates on environments. An environment supplies all free arithmetic parameters. The distinguished next variable is its head. Fixed operators have these intended effects:

- `All(P)` universally quantifies a newly supplied head while retaining the tail environment.
- `AtZero(P)` supplies zero as the head.
- `AtSucc(P)` increments the existing head.
- `Imp(P,R)` forms pointwise predicate implication.
- `Top` is the constantly true predicate.

Then one ground schema, with the metavariable P instantiated by a predicate term, expresses induction:

`Eq(Imp(AtZero(P), Imp(All(Imp(P,AtSucc(P))), All(P))), Top)`.

Parameters remain in the environment. Nested `All` operations permit unbounded quantification in represented formulas, so the intended schema is full first-order PA induction, not quantifier-free induction. Translation of an arithmetic formula is recursive: variable occurrences become fixed environment projections, arithmetic terms become composition trees, implication becomes `Imp`, and quantifiers become `All` after appropriate environment lifting. The resulting syntax has no named individual variables or binder-renaming operation in the proof search. Quantification has not disappeared mathematically; it is represented by an algebraic operator.

This is a proposal, not a completed nine-row calculus. Essential missing pieces are the exact many-sorted syntax or a proved safe all-code completion, operations for pullback and environment extension, quantifier instantiation/distribution/naturality axioms, and two explicit internal proof translations. In particular, induction over a few easy predicate constructors undershoots PA, whereas adding arbitrary full-function abstraction to NF192 is inconsistent with its fixed-point tester. Importing the whole NF192 basis also overshoots the intended arithmetic target.

The ordinary-proof compiler would translate each PA induction instance to this displayed ground instance, each substitution to pullback, and each generalization step using congruence plus `All(Top)=Top`. The reverse compiler must expand every predicate term to an arithmetic formula and turn each support row into a PA theorem. This would be a syntactic proof transformation, not an invocation of a truth predicate for all PA formulas. Neither compiler is complete in this packet, so a full allocation would not yet measure a calibrated Con(PA) machine.

There is also a more general route: enumerate all Skolemized ordinary PA axioms, including every induction instance with parameters, and search ground propositional/equality refutations. Ordinary first-order proof normalization and Herbrand expansion can be formalized in PA, which proves the required primitive-recursive bounds, including iterated exponentiation. Thus ground search is not disqualified at the PA metatheory merely because the analogous ordinary-versus-cut-free comparison can fail in much weaker arithmetic. The engineering question is the cost of the complete induction-schema enumerator and general Skolemization machinery. This route has not been compiled here; deleting those operations would not constitute a PA encoding.

## Actual emitter pricing

`price_induction.py` compiles the displayed induction row using the existing read-only PA196 stack macros. Term application is encoded by `2*Cantor(a,b)` and formula equality by `2*Cantor(a,b)+1`. Constants 1,3,5,7,9 represent All, AtZero, AtSucc, Imp and Top, respectively. The only varying input is predicate code `a`.

Measured output in `predicate-induction-price.json`:

- 23 macro tokens, including 10 term applications and one equality constructor;
- 572 primitive register instructions;
- 79 distinct source DAG nodes;
- maximum source depth 15 and maximum zero run 7;
- closed control boundary `(0,0,false)`.

These are the exact metrics of the isolated row only. Supporting logical rows, arithmetic rows, environment operations, type guards, the proof enumerator and the binary decoder are excluded. The zero-run and CI1 entry conditions also need attention before using the old allocator. No physical-state saving follows from this partial price.

## Decoder experiments preserving the existing calculus

The untouched baseline native table has SHA256 `bd8d6561273cecd4468941ef99a5f0631bf2d229de5edd737a0722533cdb36c5`. The LF-only audit copy of its dense table has SHA256 `e8bbccd4cfa325251ca95066db116b5aa766e404b0971c33c02772be1c3617a8`; the CRLF checkout copy has SHA256 `0baa23fe55eeda89167889f960a049ea341813da9c242df08cb382fe3a3155d7`. Exact paths and newline reconciliation are in `CONTINUATION.md`.

The exact decoder region has 162 states. There is one entrance from outside the region, `(75,1) -> (1,R,84)`. Exhaustively splitting every unknown tape cell read by the reference decoder yields 9,438 finite cases. Each case fixes at most 41 cells, including the marker immediately to the left of the decoder entry. Every reference case exits within 48 steps. The baseline passes the comparison on every case.

`search_decoder.py` tries each ordered pair of distinct decoder states other than dropping the entry state. It redirects all incoming edges from the dropped state to the kept state and independently chooses each kept row from the two old rows. It tested all 25,921 pairs, producing 103,140 distinct row-choice trials. All failed exact decoder equivalence. There were 114 trials surviving the initial rejection filter and receiving the complete comparison. Total elapsed time was 12.17 seconds.

`search_reroute.py` tries eliminating each decoder state having exactly one incoming edge from a decoder state. For each of 81 eligible states it tries every surviving target, both writes and both directions on that incoming row. All 63,180 trials failed. Fifty survived the initial rejection filter. Total elapsed time was 3.90 seconds.

The filters do not accept candidates. Every prospective success must replay all 9,438 cases, reaching the identical reference boundary state, tape and head. Unknown cells remain symbolic; a candidate reading outside a case's fixed cells is rejected. Search completeness here concerns only the specified one-state edits, not arbitrary smaller machines.

The public ZF209-to-ZF207 reduction changes 18 surviving rows and eliminates two states. It is a coordinated decoder transformation. Global graph equivalence did not produce a transferable state map into PA196. Its copied comparison script is reference material and was not run as a PA verifier.

## Complete-context follow-up

A later source-restricted ZF experiment exposed an important verification issue: canonical source prefixes and blank startup omit decoder returns occurring inside a single register instruction, after the prefix has been modified. Its provisional 206-state fold failed the complete primitive replay and was rejected. PA was therefore tested again against contexts collected from complete symbolic primitive executions, not just canonical source entry paths.

`contextual_fold.py` replays all 4,959 PA source primitive/branch cases with arbitrary registers and natural gap parameter. It records 7,620 interior decoder entries and 9,138 distinct symbolic fixed-cell frames. Including all 463 decoder entries in the exact blank startup yields 9,601 distinct test contexts. Each frame includes only cells fixed independently of the symbolic gap and register values; reading beyond those cells is rejected. Every baseline decoder run exits within 48 physical steps. The complete baseline primitive replay takes at most 515 symbolic steps per case.

The corrected fold search tested all 25,921 ordered state pairs and 103,140 row-choice trials in 26.03 seconds. None passed. The corresponding single-incoming-edge bypass search tested 63,180 rewires across 81 possible dropped states in 17.64 seconds. None passed. The two corrected searches therefore reject another 166,320 trials in their precisely specified local-edit classes. They do not establish a lower bound on arbitrary PA machines.

Receipts are `contextual-collection.json`, `contextual-search.json`, and `contextual-reroute.json`. No smaller candidate was emitted or accepted. The exact-word source reassociation/allocation experiment and its fully replayed 205-state table are documented in `CONTINUATION.md`.

## Internal-equivalence audit

The inspected published endpoint `PA196.Arithmetic.pa_proves_nonhalting_no_refutation` directly states the PA-internal direction `not H -> Con(PA)`, hence `not Con(PA) -> H`. It is not itself the full biconditional. The source's external nonhalting proof is also not a substitute for the reverse internal direction.

For `PA |- H -> not Con(PA)`, the appropriate conventional argument is syntactic:

1. From a coded literal halting trace, reconstruct a finite sequence of source instructions and successful proof commands. The literal table decoder and register simulation must hold for coded traces in arbitrary PA models, not just standard traces.
2. Annotate each retained formula with a finite derivation in the numerical calculus. Axiom emission inserts a derivation leaf; modus ponens and generalization append their inference constructors; stack operations only move existing annotations. Reaching the goal yields a numerical-calculus refutation. This is a primitive-recursive construction on a supplied trace.
3. Translate that finite derivation to an ordinary PA refutation. Membership is interpreted by the Ackermann bit relation, equality by arithmetic equality, and quantification by arithmetic quantification. The six heads and restricted implicational row have uniform PA proof templates. The pointed-separation gate is proved using a formula-specific finite binary-comprehension argument in PA, whose induction instance is generated from the gate's formula code. Freshness follows from the code bounds already required by the source.
4. Prove correctness of these finite proof constructors by induction on codes, traces and derivations in PA. This never requires PA to assert the truth of all its own theorems.

PA can prove totality of the primitive-recursive proof-building operations. Root subsequently reviewed the pinned physical simulation, positive continuation invariant and command soundness inputs, recording acceptance in `../review/pa196-internal-review.txt`. One presentation temporarily assumes Con(PA), maintains explicit finite proof annotations in place of the external `not_refutable` premise, and uses positive continuation plus induction on a supplied finite trace to exclude a halt. Discharging that assumption yields `PA |- H -> not Con(PA)`. Combined with the published forward implication, this closes the baseline biconditional at the conventional paper-proof level relative to the pinned compiler contracts. A concrete new coded-translator implementation and a new kernel theorem are not claimed. Any future decoder-equivalent table must still preserve the baseline's internal implications through a checked bounded trace-expansion and segmentation argument.

## Reproduction

Use `C:/Users/glaze/AppData/Local/Python/pythoncore-3.14-64/python.exe -B` with the scripts in this directory:

1. `search_decoder.py --seconds 120`
2. `search_reroute.py`
3. `price_induction.py`
4. `contextual_fold.py --seconds 180`
5. `contextual_reroute.py`

The scripts read the pinned old inputs and write only receipts/emitter data in this directory. The initial `q_emitter` import was abandoned because its historical K215 path is stale; the final pricing script instead reads the PA196 macros directly. No old path was repaired or modified.
