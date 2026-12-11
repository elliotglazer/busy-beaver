# Sources, attribution and missing dependencies

## Public work

The comparison is [R. Gutin's blank 159-state NF release](https://github.com/wlad-svennik/notes/tree/604f0f54fd564de283a92776e3c874ed9b529f9c/nf-machines-159-170-181) and the [logical independence table](https://wiki.bbchallenge.org/wiki/Logical_independence#Results_by_Theory). The 159-state release supplied the starting architecture, including unary arithmetic, binary control and proof search. The present machine uses a different formula program, command discipline, detector, control graph and blank startup. Its proof is for the literal table here.

The mathematical and formal sources include [R. Gutin and E. Glazer's pure NF 177-state verification package](https://github.com/wlad-svennik/notes/tree/604f0f54fd564de283a92776e3c874ed9b529f9c/nf-bb177). It provides the NF and NFU interfaces, Specker and function-model developments, stratified abstraction and tester machinery, and the interpretation used below. These methods and source fragments are credited to the upstream authors and contributors. The 133-state proof has its own six-row system and connection to the literal trace. The 177-state halting theorem is not assumed as a substitute for that connection.

## Pinned input for the Lean replay

Obtain [NF_177_Verification.zip](https://github.com/wlad-svennik/notes/blob/604f0f54fd564de283a92776e3c874ed9b529f9c/nf-bb177/NF_177_Verification.zip) as raw bytes and leave it compressed. It is omitted from this distribution. No script contacts the network.

| Property | Value |
| --- | --- |
| Repository revision | `604f0f54fd564de283a92776e3c874ed9b529f9c` |
| Git blob | `fdae5cbc6c7aa2f69f3339cb9b1c1f41854f3d9a` |
| Bytes | 1261675 |
| SHA-256 | `84bd445c12bd6aedb532304fb0359b4497d0a96f38c4b6a7fccdceb2bb83f994` |
| Original Lean release | [4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |

[extract.py](extract.py) reconstructs seven adapted modules from the archive. The source names in this table are relative to its `logic/src/` directory. The script records the exact slices, compatibility changes and replacements. Source hashes include comments.

| Reconstructed module | Upstream source and adaptation |
| --- | --- |
| CoreCut | `ConNF/NF/NFUCut.lean` lines 30–1139, including the named schema |
| CoreArith | `ConNF/NF/NFUArith.lean` lines 40–249 and 339–367 |
| CoreInf | `NFSpecker.lean` lines 9–1173 with tactic and existential proof adjustments |
| Interface | `ConNF/NF/Hailperin.lean` lines 602–626 and 881–884 for de Bruijn syntax and the IsNF schema |
| Syntax | `C188RelabelBasis.lean`, `VariableSyntax.lean` and `VariableDetector.lean` for abstraction and pairing |
| PortSets145 and PortInf145 | `FnSets.lean` and `FnInfinity.lean` adapted to the semantic abstraction interface and bundled Lean tactics |

[Calibrate145.lean](lean/Calibrate145.lean) specializes the tester terms of `WeakTester.lean` and `WeakCalibration.lean`. The graph construction in [PairGraph.lean](lean/PairGraph.lean) and [Universe.lean](lean/Universe.lean) follows the approach of `NFFn.lean`. Other source filenames may retain historical numerals. The sole machine claim here is the one in [Result133.lean](lean/Result133.lean).

The source archive carries `logic/Foundation-LICENSE` (Apache 2.0) and `logic/LICENSE-DominatedImplication.txt` (MIT No Attribution, © 2026 ProveIt Contributors). Retain those notices with their covered sources. The ZIP and those separate libraries are not bundled here. The component licenses are not asserted to cover the complete upstream project or this distribution. No new license grant is made in this review copy.

## The external interpretation

The bridge in [Names145.lean](lean/Names145.lean) requires **one fixed pair of formulas** defining a pure NF domain and membership for every model of NFU with Frege Infinity. The intended instances are `NFUCut.nfDom` and `NFUCut.nfEps`. In the archive see `NFUInterpretsNFEq.lean` for `Dom`, `dmem`, and `NFUCut.Model.dom_isNF`, and `NFUInterpretsNF.lean` for `nfEps`. The domain uses the constant assignment at its representative. Membership updates variable 103 to the second representative. Compare the exact predicate at the end of [Names145.lean](lean/Names145.lean). The local extraction checks the relevant signature text. The intended application of the archive theorem has not been elaborated together with the local proof.

For separate upstream verification see the archive's `logic/README.md`, `logic/environment/` and `logic/replay.py`. That project specifies Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and the remaining versions in its Lake manifest. With those dependencies provisioned, its documented invocation from `logic/environment/` is `lake env python3 ../replay.py --build ../.replay --check-manifest --jobs 4`. No such build is implied by the 145-module local result.

## Other mathematical inputs

Use classical first-order completeness and ordinary pure NF with extensionality and stratified comprehension, without AxCount. The arithmetic interpretation is PA on finite cardinals with finite-trace and syntax coding. For the arithmetic comparison see `peano` and `pa_induction` in the archive's `ConNF/NF/NFUArith.lean`. The remaining metatheorems are first-order cut elimination and Herbrand extraction for the fixed universal theory, arithmetized finite proof manipulation, the diagonal lemma and second incompleteness for the indicated interpreted proof predicate. The [written transfer](transfer.md) describes where each enters. In particular the theorem hypotheses of the conditional model results and these metatheoretic dependencies are not summarized by the Lean axiom inventory.
