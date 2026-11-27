# Finding and review ledger

| Item | Result and scope |
| --- | --- |
| Historical baseline | 243 working states for the H12 variant. External comparison by itself does not establish the requested ordinary PRA equivalence in PRA. See INVENTORY.md. |
| Alternative proof calculus | A direct ordinary Hilbert proof language with a symbol for each PR description. Requires no universal evaluator and no Herbrand theorem. All 62 typed ground certificate clauses and the auxiliary environment/action predicates are given explicitly. |
| Inlined machine | 13 binary stacks and 7,756 stack instructions before sharing. Arbitrary-register proof and termination bounds in PROOF.md. Correct stack relayout gave a smaller table; unrestricted deterministic state sharing by itself found no further reduction. |
| ROM transfer | Exact full prefix encodings and free-tree variable range preserved. Interpreter changed from bottom-up judgement stack to top-down pending goals. A separate proof in ROM-PROOF.md establishes the new search invariant and fair shortlex enumeration. |
| Finite and semantic checks | 62 success cases and every nonempty-premise corruption of the inlined clause machine, 144 inlined physical vector examples, 62 independent ROM record decodes, nine positive complete ROM scripts, 18 wrong-goal/truncation rejections and semantic table/startup mutations. |
| State accounting | 10,832 reachable working states including 1,816 loader states. The initial ROM image is generated from the blank tape. Its left exterior contains 1,538 one bits behind a checked two-zero guard; the universal frame proof accounts for them. |
| Root review v1 | ../direct-theory-review-20261127/ROOT-REVIEW-v1.md checks the direct grammar, inlined stack/tape source and common ROM mechanics; literal parsing, state counts and malformed-table controls were independently replayed. Its original scope did not include the final assembled TeX. |
| Root isolated reproduction | Five byte-copied ROM inputs in ../direct-theory-review-20261127/pra-rom-reproduction produced the identical 10,832-state and 12,548-state hashes and all original stack/window/startup counts. Its checker preceded the explicit locality guard. |
| Subsequent checker change | rom/check-core.mjs now asserts every binary macro reads only the enumerated tape positions 1..4. No generator, machine row or source theory changed. Strict window replay passes all 38,624 cases. |
| Internal bounds | Positive transformation enumerates all preceding scripts with uniform PR bounds; negative-direction extraction constructs a successful certificate from any flat halting history, including internally quantified histories. No appeal to consistency or reflection is made. |
| Smaller historical route | research/HERBRAND-PRA.md gives an internal PR pure first-order cut reduction and ground-instance extraction; historical H12 algebra compilation and physical composition remain separate. This note is outside the direct theorem. |
| Root mathematical review v2 | The coordinator accepted the full ordinary-proof and ROM composition for this literal table at paper scope in review/ROOT-MATH-COMPOSITION-REVIEW-v2.md. The subsequent typed-environment and scratch-stack clarifications were also reviewed. |
| Final strict replay | Root independently ran the five write, halt-target, quotient, premature-entry, and initialized-bit semantic mutations from byte-copied inputs. All were rejected for the intended reason. |
| PDF review | Root visually inspected every page of the 13-page manuscript at its first-pass PDF hash. pdf-qa.json binds the final second-pass version to the same 13 page rasters. |
| Publication | Local mathematical manuscript and evidence prepared for coordinator review. Remote publication and release tag are recorded by the coordinator. A separate kernel formalization has not been claimed. |

A literal search-machine count is an upper bound from this construction. No optimality or public-record comparison is asserted.
