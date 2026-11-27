# Q experiment, 19 November 2026

## Result

No reduction below the 218-state research baseline was found. More importantly, the baseline does not supply the requested internal equivalence with ordinary full-first-order Con(Q) in B = Q + I-Delta0 + Omega1. That equivalence must be proved, not inherited from the baseline's name.

The existing source acceptance proves a PRA-level correspondence with the native refutation calculus, a PRA compiler from ordinary Q refutations, and PRA nonhalting. The weak-B result uses a shared definable cut J35 and a noninterpretability argument under Con(S1_2 + Con_G(Q)). Its acceptance record explicitly excludes a full-universe consistency equivalence. This is not merely an uncompiled Lean detail.

## New measured experiments

| Experiment | Expanded source instructions | Source DAG nodes | Literal working states | Result |
| --- | ---: | ---: | ---: | --- |
| Pinned Q218 baseline | 4702 | 199 | 218 | Retained research baseline |
| Exact deterministic state bisimulation | 4702 | 199 | 218 | All classes are singleton; no reduction |
| Reallocate unchanged source, relax small retained nodes | 4702 | 199 | 218 | New allocation; no state reduction |
| Wider exact-word sharing, widths 2 and 3 | 4702 | 198 | 219 | One fewer source node, one more physical state |
| Fresh labels C(a,b)+2 and C(a,b)+1 | 4669 | 211 | 232 | Cheaper label arithmetic loses shared decoder structure |
| Fresh labels 2C(a,b)+2 and 2C(a,b)+1 | 4679 | 212 | 233 | Same failure of the source-size proxy |

Every newly allocated count is a literal transition-table count, with graph reachability from the stated start checked. The allocator checked every decoder prefix. The new tables have NOT undergone full arithmetic-runtime or startup verification because none improves the baseline. A PREFIX_PASS is not an unbounded simulation proof.

Two additional fresh-label-pool restrictions reproduced 218 and 219 rather than improving them. These are bounded search outcomes, not lower bounds.

## Conventional verification of the changes

The exact-word regrouping reconstructs the literal Q218 CADJ/guard formula and checks all 4,702 expanded instruction labels and the complete source control-flow graph against the baseline. It changes only how a fixed instruction word is grouped for decoder sharing. Thus it does not change the numerical calculus, its inference rules, or which ordinary-proof translation obligations remain. Widths 2 and 3 produced the same source SHA256.

The fresh-label experiments use already preserved source proposals, but this campaign newly allocated and counted their literal tables. Let C be Cantor pairing. C(a,b) is at least both a and b. For k=1 or 2 the two positive distinct offsets kC(a,b)+2 and kC(a,b)+1 therefore give distinct labels greater than a and b. The CADJ matrix has no other free labels. Renaming the two bound variables throughout that matrix is legitimate alpha conversion. Its local proof translation uses a fixed formula pattern and polynomial numerical expressions; it does not invoke cut elimination. The former 4C+tag expressions reused formula-constructor machinery, whereas the smaller expressions require new decoder subtrees. The measured tables became larger.

The bisimulation check begins with a single class for working states and a separate halt class. It repeatedly splits by the pair of transitions, retaining written symbol, move direction, and destination class. Its stable quotient preserves every initial tape, head position, state, and exact number of successful steps. Eleven refinement rounds yielded 218 classes. This rejects only ordinary same-head/same-tape state quotienting; it does not exclude context-sensitive sharing.

## NF192-inspired calculus proposal

There are two different ways to make Q search variable-free.

1. **Ground arithmetic algebra.** Use application and constants for zero, successor, predecessor, addition and multiplication. Search eleven ground implication/equality families with modus ponens. This is already our old construction. A quotient/model argument gives external Q equiconsistency. Replacing Q218 by this construction would reproduce the known weak-base problem, not solve it. Q195's exact nonhalting was conventionally proved in the intended B; no B-proof of its equivalence with ordinary Con(Q) was obtained.

2. **Ground algebra of ordinary proof objects.** Let closed terms represent complete first-order formulas, contexts, and ordinary derivations, including quantified cuts. Constructors/checker equations perform capture-avoiding substitution, freshness tests, and local inference checking. The search manipulates only closed data terms, while the data retain first-order quantifiers. The useful required theorem is a uniform compiler and extractor between ordinary Q proof codes and these proof objects, with both code bounds and correctness proved in B. A DAG/list representation must retain shared proof rows rather than expand them into trees. This is a new proposed architecture, not an implemented or priced candidate.

The second proposal avoids the unjustified step of eliminating all quantified cuts. It does not by itself solve the literal-trace problem. The existing HFS trace construction has separate resource bounds and only a cut-restricted weak-base result. A proof-object verifier of polynomial cost in proof-code length still needs a justified deterministic enumeration history and a code for the full literal computation in B. The present review does not claim this is impossible; it identifies the exact outstanding proof obligation.

The existing physical-envelope proof makes the issue quantitative. For p=c+v+256 it uses V=2^(p^3), a source-history bound H=2^(V^2), and a native time bound 65536 H(5H+1230). Binary tape stacks are bounded by 2^(m+2048), after which the fixed square-pair Vec/nth representation adds further history-coding costs. The constructions are proved under explicit iterated-exponential existence guards, subsequently supplied on J35. B does not have unrestricted exponentiation totality, so these guards cannot simply be dropped. They are upper bounds from the current protocol, not lower bounds for every possible implementation.

A nondeterministic verifier supplied with a proof could avoid enumerating all earlier candidates. It is not the requested deterministic blank-start machine. Simulating it by deterministic exhaustive search restores a search history. A proof-directed speedup, different enumeration, or compressed certificate is a legitimate research direction only with an internal conversion to the intended literal halting formula. Changing that formula to a succinct-computation proxy without its internal comparison would change the task. Even changing the vector coding needs a comparison justified in B, rather than a general stronger-metatheory equivalence of finite sequence encodings.

Root has located a primary metatheoretic result that B proves ordinary Con(Q) equivalent to Con(B). If independently confirmed with the exact coding, it allows a B-consistency calculus as an alternative target. It does not turn the current J35 trace implication into a full-universe equivalence and has not been used as an assumption of any count above.

## Reproduction and limits

Run table_audit.py, then regroup_exact.py with the Python 3.14 executable recorded in receipt.json. The regrouping script supplies only the four attributes consumed by the legacy DP module instead of importing an unrelated historical K215 experiment with a moved input path. No reference file was edited.

The allocator is the pinned read-only lanes/integration/allocate_pa196.py, with --limit 15, the existing Q startup-protected rows, and output directories in this campaign. All optimization is bounded. No Lean/Lake, remote computation, unbounded machine run, proof replay, or new proof-status promotion occurred.

The best measured eligible research baseline remains 218 states. No machine in this packet is accepted as meeting the newly explicit B-internal ordinary-Con(Q) equivalence.

## Recovered obstruction and a separate positive lemma

The subsequent214-state original-point symmetry-removal probe has a stronger mathematical obstruction than the first packet recorded. The older archive already contains a decidable model of full CADJ with point E(u,y), IRR, serial E and both forward R transports. It refutes reverse-container transport and rules out an ordinary finite-dimensional Q interpretation, even with quotient relations and finite parameters. This is recovered evidence, not a newly discovered countermodel. Q190-STEP1.md now carries the correction.

The215-state reversed-point probe is not covered by that countermodel. A new conventional proof shows that ordinary first-order CADJ with point E(y,u), under the same other axioms, implies E reflexivity, symmetry and transitivity. The proof first obtains row complements and equality of E-related R columns, then uses a row containing each object to expose E columns in the reversed CADJ matrix. The exact proof and the distinct remaining native-calculus obligation are in REVERSED-CADJ-ADAPTER.md. The local diagnostic checks its Boolean steps,169 whole-integer-line original-CADJ tuple cases, the reverse-container counterexample, and why the archived model fails reversed CADJ. Those checks are not a native derivation or an unbounded machine proof.

No new table was compiled in this follow-up. The native quantified adapter, full-universe B computation bridge, and count at most190 all remain open.

A further native extraction produced two closed checked lemmas, detailed in NATIVE-REVERSED-CADJ-PARTIAL.md. Reversed CADJ's matrix gives an existential E-related member, and a complement matrix gives its disjointness consequence at a named label under explicit quantified target-vacuity. The63-template dependency closure uses only GEN,H1,H4,H5,H6,MP,R8. It contains no SYM, gate axiom or substitution oracle. Neither lemma supplies the positive specialization needed to complete reverse column transport. The native adapter is therefore still open.

## A complete logical repair was priced

The next experiment changes H5 to provide a mutual-E witness and changes the CADJ point to mutual E, while deleting the separate SYM head. This supplies both membership transports and the neighborhood witness directly, so the reviewed native neighborhood/CADJ adapter has a finite conventional proof without the earlier circular universal specialization. It is sound when E is ordinary equality. The complete mathematical recipe is in MUTUAL-WITNESS-REPAIR.md.

Four full emitted programs, each with5,228 instructions, were allocated. Their actual counts are229,229,230,231 working states. All pass decoder-prefix checks and preserve the2,181 source instructions and control edges outside the two changed intervals. None improves218. No additional full-runtime or startup verification was run for these non-improving tables. The separate full-universe B literal-halting equivalence remains open. See mutual-witness-source-price.json and mutual-witness-receipt.json for formulas, hashes and counts.

## Symmetric equality was implemented and priced

A separate complete experiment changes E(a,b) to4 Cantor(min(a,b),max(a,b))+3. Symmetry then becomes propositional identity, so the original witness and original-point CADJ can be retained without an emitted SYM head. Noncanonical residue3 numbers receive explicit constant-false semantics; they are not silently identified with canonical equality atoms.

The actual source adds a12-instruction in-place sorting stage to the E constructor, changing all10 calls. Its243 bounded constructor tests pass, and the companion note gives the comparison/restoration invariant for arbitrary natural inputs. The resulting full source has4,631 instructions and219 DAG nodes. The allocated literal table has240 working states and PREFIX_PASS. It is larger than Q218, so this bounded round stopped without additional full-runtime or blank-startup verification. The full-B consistency equivalence remains open. See SYMMETRIC-E-MINMAX.md and symmetric-e-minmax-receipt.json.

## The full-B trace obligation was made precise

FULL-B-TRACE-BOUNDS.md separates the numeric proof code p from its binary length |p|. It gives explicit bounded circuit evaluation and a B proof that two circuit prefixes satisfying every literal transition agree, without collecting a flat history. A fixed two-state shuttle proves that a generic conversion from such succinct prefixes to dense binary histories would imply total exponentiation. This is not an impossibility theorem for a particular Q-inconsistency-conditional halting conversion.

For a regular proof enumerator with B-verified exact block timing and random access to every literal microstep, the note proves a sufficient-conditions theorem: an ordinary refutation p yields a circuit tableau whose code has polynomially many bits in |p|; an arbitrary halting circuit tableau of duration N yields an ordinary refutation code at most N+1. No Herbrand or cut-free predicate is used. The missing implementation is now explicit: a literal machine whose reset, single-tape compilation, verifier, and input-length-dependent block clock satisfy those conditions. Q218 has no such result.

Dense-history acceptance remains stronger than that resource argument. If p_0 is the first accepted numeric code, the dense format supplies 2^(p_0). A necessary conditional existence statement and a sufficient explicit exponential guard are recorded. Neither their removal nor a B comparison with Q218's frozen HFS trace is proved. The next concrete design step is a binary-candidate ordinary-proof checker with data-independent complete sweeps and reset, followed by an exact literal timing proof. No new machine was allocated in this round, and the <=190 target remains unmet.

## Ordinary proof verification and a fixed finite program

The ordinary source convention is now explicit and executable in q/ordinary_q_checker.py: the exact archived H_Q/G Hilbert predicate, with all seven Q axioms, six equality axioms, quantifiers, unrestricted MP intermediates, and shared earlier-line references. The independent iterative parser compares flat syntax spans and never expands substitutions or proof trees. The paper identity translation to Con_G(Q) and polynomial B bounds are in ORDINARY-Q-CHECKER.md. All 25 valid theorem-prefix fixtures and 37 invalid mutations pass; default refutation mode rejects every valid prefix. Deep-binder and large-label checks also pass. Root separately checked thousands of substitution cases with its own AST oracle, recorded in review/q-checker-substitution-review.json.

A further lowering is complete in a stated small first-order instruction language. The exact QIL program explicitly implements binary G decoding, parsing, substitution, all rule checks, and the shared proof loop. It has 41 functions and 584 instruction forms. Including all finite axiom data and the symbol table, its serialized size is 25,629 bits, stored in 3,204 bytes. The deserialized program passes 24 theorem prefixes and 17 rejection cases, with all prefixes rejected in refutation mode. See ORDINARY-Q-FIXED-PROGRAM.md and ordinary-q-fixed-program-receipt.json. These are reproducible program counts, not binary TM state counts. The flat-heap interpreter, literal compilation, exact physical schedule, and blank-start enumeration remain uncompiled.

The previously open conditional dense-history obstruction has now been resolved negatively for the specified numeric-exhaustive-enumerator architecture. Root constructed a B cut model with an ordinary Q refutation but without the exponential witness any such dense accepting history would require. The argument also covers a B-total accepted-code extractor with polynomial output bit length. This worker independently checked both versions in DENSE-ENUMERATOR-INDEPENDENT-REVIEW.md; the root proof is review/q-dense-enumerator-obstruction.md. This updates the earlier paragraph's status. It is not a lower bound for all Q machines. Circuit-tableau halting remains an explicitly unaccepted research encoding, and no full-B dense equivalence is claimed.
