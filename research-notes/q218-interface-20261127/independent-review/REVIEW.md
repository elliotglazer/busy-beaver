# Independent review of the live-interface components

27 November 2026. Reviewer: root. This is an additive research review, not a champion release or a completed machine theorem.

## Accepted paper components

I read LIVE-INTERFACE.md, live_interface.py, schedule_compiler.py, active_ui.py, LOCAL-UI-AND-SCHEDULING.md, general_ui.py, delta_codec.py, CLOSED-UI.md and closed_macro.py. The exact original-interface inputs and earlier comparison sources are pinned in occurrence-check.json. CLOSED-UI.md has SHA256 0e3bd712c19fcfaae03ce4578cc2a36097a69b0085bd9143c55ee55cee092878.

The original live-state transition relation has a sound lift to immutable occurrence graphs. Give each live slot a distinct allocated occurrence, each live edge its actual child, and each fact its earlier original Horn row. A drop compacts every accessible reference and turns the deleted object's incoming edges stale. Its old concrete occurrence remains in the witness heap. A fresh object is a fresh occurrence, even if its constructor shape equals an old object. Every matched variable has one slot throughout the head and premises; a constructor match must see all its required children. A stale child fails even a variable match. This proves preservation of the ground clause instance. No numerical inequality of slots proves Ne.

The lift works for any hidden realization satisfying this invariant. Therefore joining search paths at the same abstract state does not splice incompatible histories: replay only the selected predecessor path from the empty state. Each positive terminal path yields an acyclic occurrence graph and the same 49-rule Horn relation with literal Th(F). Unused or stale data never becomes a new axiom.

The last-use compiler is a correct supplied-certificate construction. Its accessed sets include every root examined by each fixed rule pattern, and every fact argument remains through that fact's final use. Later-needed children remain continuously live from allocation. This gives a polynomial action list, not a logarithmic peak bound. The explicit family retaining one label per pending binder disproves the logarithmic claim for the build-once scheduling policy alone. Selective reconstruction can be much smaller.

The local zero-UI construction has the claimed logarithmic interface bound for explicit input formulas. Heavy-first traversal leaves only logarithmically many sibling packets. A completed packet contributes at most two opaque roots and one ST/SF fact. Endpoints appear in creation order. Under the delta wire, their successive large indices differ by a constant; permanent O/Z/F indices have fixed cost. Only a fixed number of temporary pointers can span the pending packets. Blocking binders use an opaque unchanged body and actual nf-block/sf-vac, so their descendants are not also recursively substituted. These points cover both the number of packets and the encoded bit cost, not just an object-count estimate.

The closed-term extension is also sound at paper level. Its retained flag is established by actual Z/S/A/M construction and remains true after forgetting children. An NT macro expands on the same immutable occurrence DAG using original nt-Z/S/A/M clauses, with shared child references and a cache keyed by label occurrence and term occurrence. At most quadratic many original rows are emitted from a path of H actions. This is an admissible macro with an explicit syntactic expansion, not an oracle for arbitrary properties of forgotten objects. It preserves the local logarithmic bound for explicit closed substitution terms.

## Ordinary proof extraction: concern and resolution

An occurrence DAG can represent an exponentially large formula tree. Proof-row sharing alone would not justify polynomial ordinary-Q extraction. I raised this concern, then read the existing DAG-UI.md, DAG-QUANTIFIER.md and q-dag-proof-simulation-review.txt in full. The other Q reviewer independently reread those sources as well.

The existing construction specifically addresses this issue: term nodes become existential tuples of local value equations, while formula nodes become explicit signed evaluation games with one previous-stage occurrence. Heights are fixed per node with dummy padding; coordinate independence and the supplied ST/SF witnesses pay the substitution cases. It constructs new ordinary formulas and ends in ordinary False. Its internal arguments are project proofs, not an appeal to a new published theorem. The earlier paper acceptance therefore applies to this precise Horn-DAG relation. The concern is resolved by that existing argument; it is not recorded as a new gap. A complete executable printer for that general construction is still absent.

## Independent finite evidence

Invocation: bundled Python 3, root_occurrence_v1.py from this directory. The script does not call live_interface.replay, Objects.match or check_proof. It checks each actual action against a separately retained immutable graph, original clause matching and actual earlier concrete row references.

Result: 267 paths, 14,726 actions and 528 ground Horn rows passed. Inputs include new active-binder UI counts, mixed multiplication/addition/quantifier formulas and deterministic randomized create/drop/derive histories. The six negative controls test stale edges, reanimated edges, live fact arguments, rebound facts, repeated variables and two separate occurrences of the same label. All rejected. These are finite implementation checks; the general statements above rest on the stated inductive arguments.

The first invocation failed because this independent fixture used q.S instead of the checker's q.Succ constructor. The fixture was corrected before the passing run; no production-source change was made. The tested file is root_occurrence_v1.py. A stalled earlier write request was terminated before a physical checker file was observed.

The delta codec was inspected as a self-delimiting binary representation. Different accepted encodings of one state would not invalidate the cardinality bound; the chosen encoder has a decoder inverse, so canonical state encodings inject into words of the stated length. No bit-cost claim about arbitrary nonbinary Python strings is needed.

## Remaining obligations

No argument here gives a logarithmic-bit live schedule for an entire arbitrary Q refutation or some suitable alternative refutation. MP requires the same live antecedent occurrence, not two independently built equal trees. Local UI and local formula construction do not resolve that issue. The literal binary implementation and a state count of at most 218 remain open. This review does not certify later lexical-normalization files, a full ordinary proof printer, the proposed P_flatFour compiler, or a B-qualified machine.
