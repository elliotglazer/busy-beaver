# PRA241 claim and evidence inventory

| ID | Claim | Argument and evidence |
|---|---|---|
| P241-ordinary | The endpoint is ordinary first-order PRA consistency, including quantified intermediates and all primitive-recursive descriptions. | Complete manuscript, sections from the proof conventions through the equational/H11 comparison. The unchanged source argument and its reviewed objections are bound in the [PRA243 release](../../releases/pra243-pra-v2.0.md), including its [application inventory](../pra243/research/pra243/APPLICATIONS.md). |
| P241-search | H11 refutability is equivalent to acceptance of the actual carried-store command search. | Manuscript sections on registers, command-word enumeration, and extraction of a Horn proof. The inherited proof uses witness annotations, not a truth predicate. |
| P241-edits | The six changed rows retain every source-defined instruction contract on arbitrary finite files. | Manuscript final sections; pra241/check.py; all 5,117 affine cases on 3,954 source sites. The independent review checks the complete checker diff and 15,351 concrete whole-file runs. |
| P241-quotient | The two merged classes preserve every literal transition and halt status. | Six-row section; complete 486-row sparse map to 482 dense rows. Classes are {519,1307} and {577,578}; native 254 alone maps to halt 241. Determinism lifts dense histories from the native start. |
| P241-time | Both proof/history transformations are primitive recursive and justified inside PRA. | Literal-time section. Maximum symbolic count 542 is below the inherited factor 600; outside-span constant 86. The unchanged source-level bound composes with this physical bound. |
| P241-replay | Essential implementation checks reproduce from pinned release inputs. | Portable publication replay, four commands, 22 manifest entries, four exact receipts, all inputs unchanged afterward. Deliberately matched sparse/dense halt corruption fails the semantic check. |
| P241-document | The release includes the complete assembled proof and readable PDF. | 24-page TeX/PDF, all pages rendered and reviewed. Original candidate materials and author notes are preserved byte for byte. |

These checks support the indicated applications. Finite samples supplement the uniform file and arithmetic arguments; they do not replace them. The new physical transfer invokes no new external mathematical theorem. All inherited dependencies and their resolutions remain in the prior pinned release and the complete manuscript.
