# K215 optimization research

Goal: minimize a deterministic two-symbol Turing machine whose blank nonhalting is equivalent to Con(ZFC), starting with primary K215. Preserve that mathematical target while researching adjustments to K and its complete calculus.

## Reference and workspace rules
- Pinned reference: VladimirReshetnikov/ProveIt commit c9dc79323429112c698100f3226a6e4d56c8b782, primary candidate-k215.
- Baseline dense table SHA256: fdbcef0825886035c3091c8537a69535bc96f9e265f0ae45863543d40ae70090.
- All original references, published proof projects, and the old PA/MM0 project are read-only.
- Workers own only their assigned lanes/<name>/ and research/<name>.txt. Root owns review/, this file, and the shared candidate ledger.
- No publication, replacement of the certified table, or change to an old frozen proof target is authorized by this research task.

## Evidence discipline
- Separate mathematical equiconsistency, numeric-calculus completeness, source semantics, and literal machine simulation obligations.
- Distinguish formula size, expanded primitive length, unique DAG nodes, allocator feasibility, literal states, bounded tests, and unbounded correctness.
- A smaller unverified table is a candidate, not a new verified record. Never count a conditional equivalence as unconditional.
- No added axioms, admitted final bridges, or redefinition of ZFC consistency.
- Preserve exact pins and a reproducible command for every measured candidate. Record failed experiments briefly so other lanes do not repeat them.
- No heavy proof compilation, proof replay, or bulk output generation locally. Small bounded source/compiler analyses are allowed. Heavy verification belongs on authorized remote capacity.
- Keep dependencies and output small. Do not copy entire old build trees or large certificates.

## Parallel lanes
- equality_seed: research/equality-seed.txt
- formula_encoding: lanes/formula-encoding/, research/formula-encoding.txt
- k_schema: lanes/k-schema/, research/k-schema.txt
- logical_basis: lanes/logical-basis/, research/logical-basis.txt
- emitter_sharing: lanes/emitter-sharing/, research/emitter-sharing.txt
- physical_folds: lanes/physical-folds/, research/physical-folds.txt
- ground_presentation: lanes/ground-presentation/, research/ground-presentation.txt
- root: integration, exact baseline identity, independent checking, decision ledger

## User reassignment on 2026-11-12
Keep eight total research slots. Five remain on K215 including root; three now research meaningful contradiction-search machines for weaker arithmetic theories:
- ground_presentation now owns lanes/q-machine/ and research/q-machine.txt (Robinson Q).
- logical_basis now owns lanes/efa-machine/ and research/efa-machine.txt (EFA).
- k_schema now owns lanes/pra-machine/ and research/pra-machine.txt (PRA).
Preserve their completed K research artifacts. The new machines must come with a precise theory and complete proof-search interpretation, not a trivial nonhalting loop justified by a stronger metatheory's consistency proof.
- root additionally owns lanes/integration/ and review/*.json.
- equality_seed additionally owns lanes/equality-seed/.

## Additional user reassignment: weak-arithmetic BB independence
- equality_seed now owns lanes/q-bb-independence/ and research/q-bb-independence.txt.
- Updated explicit target: prove in classical Rocq OR Lean that T = Q + I-Delta-0 + Omega-1 does not decide BB(196), using the published PA196 champion. The Q/EFA/PRA machine research remains independent work.
- Required context is the chat "Define a Q cut with closure" and its local outputs. Treat its mathematical claims as material to audit, not as checked formal theorems.
- Use the fixed numeral 196 for this lane. State exact consistency assumptions and distinguish no provable numerical upper bound from other meanings of independence. Do not import a Lean endpoint as an unchecked Rocq axiom or count a conditional transfer theorem as the completed result.
- Preserve completed K equality/semantic artifacts. Four slots now remain on K including root, three on Q/EFA/PRA machines, and one on weak-arithmetic BB independence.

## User-approved Lean route for BB196 (2026-11-12)
- The user instructed us to use Lean if it is faster. The active implementation now uses pinned PA196 Lean results directly; preserve completed Rocq modules as read-only prior work.
- equality_seed owns lanes/bb196-lean-weak-theory/ for exact Q + bounded induction + Omega1 and PA containment.
- physical_folds owns lanes/bb196-lean-bb-bridge/ for the genuine all-machine arithmetic BB bound and its internal PA implication to PA196 nonhalting.
- emitter_sharing owns lanes/bb196-lean-build/ for the smallest reproducible pinned dependency/cache/build route.
- Root owns exact target review and approval, source fidelity, the frozen manifest, and integration. No unseen final declaration is frozen; no unapproved sorry or axiom is added.
- Prepare and elaborate exact source-facing definitions and endpoint types before asking the author to freeze them. Planning notes and conditional helpers are not completed endpoints.
- Every BB bound must cover all machines under the stated 196-state binary convention. An externally truth-equivalent special sentence does not replace the intended arithmetic formula without a proved and consumed internal PA comparison.
- Foundation and PA196 dependency source/artifacts remain read-only. Do not update pins, delete dependency artifacts, or run a heavy local rebuild. Use existing compiled caches if exact; otherwise build on authorized remote capacity.
- Current allocation: root and formula_encoding on K; ground_presentation on Q; logical_basis on EFA; k_schema on PRA; three slots on Lean proof/build work. This supersedes earlier lane counts, not the full research goals.

- Temporary EFA runtime task: formula_encoding additionally owns lanes/efa-runtime/ to allocate and check the exact frozen20 source; logical_basis retains EFA mathematical calibration ownership. Existing EFA sources and schemas are read-only to that runtime task.

## Author-approved BB196 targets, 2026-11-13
- Exact three declarations and their complete definitions were approved in FullDeclarationReview.txt. Root manifest: targets/manifest.json.
- targets/NoUpperBound.lean, NoValue.lean, TrueValueIndependent.lean are now SEALED/PROVED. Exact approved statements and meaning inputs are unchanged; final exports, exact-type consumers and axiom closure passed, with an independent closure audit. Historical draft hashes remain in targets/manifest.json.
- Approved meaning inputs _OmegaProbe.lean (45b84f90...) and DefinitionsProposal.lean (2622a3b8...) are read-only. Changes to their types or definition bodies require a versioned author ruling.
- Providers must not import draft targets. While a target is DRAFT_SORRY its registered provider is quarantined from other production modules. Root seals only after exact proof, compile, axiom and independent statement/consumption audits.
- equality_seed owns the registered EndpointProvider.lean in its current weak-theory lane; root owns frozen anchors and manifest.

- Temporary PRA runtime task: formula_encoding additionally owns lanes/pra-runtime/; k_schema retains PRA mathematical calibration. Existing pra-machine source/schema/table pins are read-only to the runtime task.

## User priority: Q195 or lower, 2026-11-13T05:12:53.521621+00:00
- Prioritize reducing accepted Q198 to195 states or fewer, then update the Lean development.
- Pause K/PRA/EFA optimization; preserve their accepted candidates and completed artifacts.
- Seven worker lanes now support Q source/logic/allocation/audit or read-only Lean bridge readiness. Root assigns exact lane subdirectories in messages.
- Sealed BB196 statements stay unchanged. Do not infer that external Con(Q) calibration already supplies the internal weak-arithmetic bridge needed for a smaller BB theorem. No new Lean endpoint is frozen or claimed until exact statements and dependencies are reviewed.

## Active continuation 2026-11-13T05:31:39.874526+00:00
- Q195 research threshold is achieved. Its ground-calculus consistency has a bounded-arithmetic proof route; the exact literal-machine consequence requires the separate audit below. Do not claim BB195 independence or its impossibility from this alone. Keep the sealed BB196 proof unchanged.
- Current priority is a <=195-state full-strength search: bounded originalPA196 antecedent-permutation probes and a complete full-FOL Q/AS alternative. No new Lean target is approved.
- Full-FOL AS best source currently206 DAG nodes, not206 physical states; no allocation accepted. Fixed-container PA0/1 probes are conventionally sound but measured negative.
- Keep source-price results, finite tests, conventional proof recipes and kernel proofs distinct.

## User-requested parallel priorities 2026-11-13T05:46:07.518913+00:00
- Continue the exact literal Q195 weak-base decision audit alongside the search for a more viable <=195-state independence candidate.
- equality_seed: bounded ground/command truth and exact source-loop partial correctness. logical_basis: exact HFS Nth-to-bounded-lookup reduction. physical_folds: literal-to-M6 trace transfer. formula_encoding and emitter_sharing independently review these arguments.
- k_schema and ground_presentation: new complete-calculus/theory alternatives and bounded source pricing, avoiding recorded negative probes.
- Current expectation is T proves Q195 nonhalting, but do not treat the exact literal conclusion as established until every layer is justified conventionally; distinguish that result from a kernel proof.
- The user asked to keep both tracks active. No new Lean endpoint is approved, and the sealed BB196 proof remains untouched.

## User correction 2026-11-13T05:46:34.347418+00:00
- Stop all attempts to reduce PA196. The user wants the alternative search to address Q directly.
- Preserve the parallel literal Q195 weak-base audit. Alternative research must concern Q/N/AS and the proof-theoretic gap between ground consistency and full first-order Q consistency.
- k_schema and ground_presentation are reassigned exclusively to Q-specific calculus or theory remedies; no further PA196 layout/axiom pricing.

## Explicit allocation 2026-11-13T05:48:14.916032+00:00
- User requests one optimizer each on EFA, K214 and PRA: formula_encoding owns EFA; physical_folds owns K214; emitter_sharing owns PRA.
- equality_seed and logical_basis retain literal Q195 weak-base proof work. k_schema and ground_presentation retain Q-specific alternative calculus/theory work. Root coordinates and independently reviews.
- No PA196 reduction work. The sealed BB196 proof and all accepted tables remain unchanged.

## Closed mathematical milestone 2026-11-13T05:52:04.396457+00:00
- Exact Q195 nonhalting is now conventionally proved in T=Q+I-Delta0+Omega1. Evidence: review/q195-weak-base-nonhalting.json. This is not a kernel theorem and does not decide BB195.
- Keep Q195 and all proof notes. Equality_seed and logical_basis now support the Q-specific full-first-order alternatives; no unapproved Lean target is introduced.
- EFA304 is the current accepted research candidate, preservingEFA308 as history. Evidence: review/efa304-accepted.json. Other accepted counts remainK214, groundQ195, PRA248.

- Update 2026-11-13T05:53:09.935514+00:00: EFA303 supersedes EFA304 as accepted research candidate, via primitiveJ25 and a checked280-line symbolic adapter. Preserve304/308 history. Full first-order Q223 is only a provisional allocation pending remaining package checks.

## Restored seven-worker allocation 2026-11-13T05:57:29.034096+00:00
- Explicit user request: four agents focus on T=Q+I-Delta0+Omega1 versus BB195. They are q195_metatheory, q195_theory, q195_epsilon and q195_machine. Their existing lane ownership is respectively logical-basis/bb195-metatheory, k-schema/viable-alternative, equality-seed/full-q-n-calculus and q-machine/viable-alternative.
- efa_optimizer replaces formula_encoding in efa-runtime/efa-next. pra_optimizer replaces emitter_sharing in emitter-sharing/pra-next. k214_optimizer replaces physical_folds in physical-folds/k214-next. Previous workers no longer appear in the live inventory.
- Root coordinates, independently audits accepted packages, and maintains shared status. Preserve all prior notes and artifacts.

## Accepted research updates 2026-11-13T06:02:52.124010+00:00
- Full-first-order Q223 is accepted as a research baseline. PRA244 supersedes PRA248, with the194-line uniform right-identity derivation. Evidence: review/q-full223-accepted.json and review/pra244-accepted.json.
- CADJ+IRR comparison with Q passes independent conventional review, retaining SYM. Source202DAG awaits separate literal-machine checks. No new kernel theorem or BB195 result is claimed.

## User-directed champion Lean verification 2026-11-13T06:08:03.669751+00:00
- Stop new K/ZF, PRA and EFA optimization. k214_optimizer now owns lanes/k214-lean/, pra_optimizer owns lanes/pra-lean/, efa_optimizer owns lanes/efa-lean/. Their old research outputs are preserved.
- Accepted targets are K214, PRA243 and EFA303, with exact source/table pins in review/champions-lean-preparation.json. This is a preparation record, not an approved Lean declaration manifest.
- Root owns lanes/champion-lean-build/ and the shared build/dependency context. Reuse the single pinned PA196 checkout/cache; no three-way Foundation/Mathlib duplication. No heavy local compilation.
- Prepare exact final declarations and complete definitions for independent review and author approval before freezing. No custom axioms, hidden hypotheses or unregistered sorry. Distinguish literal-calculus verification from full intended-theory consistency comparison.
- Four Q research agents continue. Sealed BB196 targets remain unchanged.

## Author-approved champion Lean declarations, 2026-11-13T06:33:33.069117+00:00
- Eight exact targets for K214, PRA243 and EFA303 were approved in review/ChampionDeclarationReview.txt, SHA256 bd9fc4e5e60874405b854f7b0e11f6ee164c9156985fea9ecc80b34086f86834. Sole manifest owner: targets/champions-manifest.json. They are DRAFT_SORRY / FROZEN_UNPROVED.
- Exact files live beneath lanes/champion-lean-build/project/Champion/. Do not alter their declarations or the three approved Meaning.lean files. Root owns their integration.
- Draft target and registered provider modules are quarantined from production imports until sealing. No unregistered sorry, admit, or custom axiom. review/check_champion_drafts.py checks exact approved bytes and quarantine; it does not certify the mathematical proofs.
- K214/PRA/EFA workers extract independent source dependency slices before downstream proof tasks. All heavy builds remain on AWS using the single pinned checkout/cache.
