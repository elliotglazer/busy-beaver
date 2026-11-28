# PA184 reverse calibration notes

This paper uses the 45-page release as a mathematical premise. Its new claim concerns the metatheoretic size of the reverse witness map and the proof of an exact BB numeral. It does not give a SEFA proof of the full calibration biconditional. The fixed implication inside ordinary PA uses the existing PRA paper.

| Operation | Evidence in the release TeX (line numbers) | New bound |
|---|---|---|
| Tape/register prefix | 2123–2161 | Literal quadratic T; register prefix can be cut after linear many source instructions. |
| Register/command prefix, failed SHIFT | 2164–2186, 2209–2224 | Operand bounds from matching trace; fixed polynomial macro expansion and boundedly many annotations. |
| Ordinary front end | 1616–1638, 2940–2969 | Fixed proof templates on decoded flat formulas; induction with parameters, no truth evaluation. |
| Ordinary numerical emitter | 2970–3030 | Bound path duplication and local context transformations in flat form before computing HFS row codes. |
| Underlying recursion graph witnesses | 2403–2434, 2456–2472, 2480–2577 | Estimate direct trees and numerical records separately from the witness lists; fixed graph strata. |
| Singleton Foundation provability | 2580–2642 | Increasing-code flags, actual ten rules, numerical induction matrix and both graph polarities. |

The physical, command and ordinary schemas are inherited proofs, not independently reimplemented here. The size-sensitive claims for independent review are the fixed bound on local expansion in the named front end, the absence of recursive recompilation of just-generated proofs at the numerical emitter, and the distinction between graph outputs and auxiliary graph witnesses. Positive estimates depend on these properties for the indicated release. The older release’s general primitive-recursive majorant alone would leave the descent unfinished.

Two separate startup experiments remain at pa-startup-recompile. All 184 states and 367 rows occur already in the union of dispatch, return and protected arithmetic requirements. The bounded search tried all 184 designated starting states on each of three tapes (blank or a single adjacent one on either side), allowing 50,000 steps. Nine cases reached the prescribed initial register frame. No case could eliminate a working state while retaining the runtime state labels. This optimization result has no bearing on the metatheorem.
