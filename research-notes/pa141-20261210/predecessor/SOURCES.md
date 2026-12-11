# Sources, changes and credits

## Mathematical dependencies

**PA184 project.** Use the [version 3.0 release](https://github.com/elliotglazer/busy-beaver/blob/0df5cbb4fed7458515137443e739ed7ef389a873/releases/pa184-pra-v3.0.md) in Elliot Glazer's Busy Beaver repository. The [paper and inventory](https://github.com/elliotglazer/busy-beaver/tree/0df5cbb4fed7458515137443e739ed7ef389a873/research-notes/pa184-20261127/protocol-a-3.0) give the exact ordinary predicate, proof emitters, arithmetic interpretation and PRA conventions. Read pa184-pra.tex or pa184-pra.pdf together with INVENTORY.md. The imported arguments and splice points are specified in [Transfer](TRANSFER.md). The earlier conditional release is insufficient for this purpose. The PA184 project's review applies to its own work.

| Public file | SHA-256 |
| --- | --- |
| pa184-pra.tex | `e9a34167822e483b654d4e9a9f955456a9d47817ae5319e3fe66cb993a753383` |
| pa184-pra.pdf | `67a13ca6fae29a534a16541038796ca5937266d943f5bb94ebec495db53a62e2` |
| machines/pa184/pa184.tm | `8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197` |

For the underlying ordinary definition use [James Chang's BusyBeaver](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc), particularly PA196 and its vendored Foundation. Use the exact anchors in the inventory rather than substituting an arbitrary predicate for provability. The comparison table and the public proof sources are linked by revision and omitted here. They are unnecessary for running either local check. The paper theorem depends on the mathematical imports even if both checks pass.

**Logical templates.** Use [Cryptids, Zf173 logic](https://github.com/google-deepmind/cryptids/tree/ab67d842db2f8a93efec9419fcdcb9ed19f495df/Cryptids/Semantics/Zf173), especially CGB2Core.lean for the ordered Łukasiewicz deductions and contextual and fresh-name natural deduction templates through nd_to_cgb2, and FOLCore.lean for the ordinary rules. These are sources of syntactic constructions. Replace the original axioms and set interpretation by [Calculus](CALCULUS.md). Read the propositional derivation directly in [OwnCore](logic/OwnCore.lean) with the new coding. The source credits Jan Łukasiewicz's single axiom and Christoph Wernhard and Wolfgang Bibel's [Investigations into Proof Structures](https://arxiv.org/abs/2304.12827) for the condensed detachment derivation.

The numerical consequence uses the standard second incompleteness theorem for the ordinary PA predicate, plus numeralwise verification and deterministic padding as specified in Transfer. No ZF or NF machine theorem or stronger target consistency assumption is used.

## Machine lineage and modifications

Credit James Chang for the [ZF192 machine and register protocol](https://github.com/jamesyc/BusyBeaver/tree/bd3f7575b2277addb6c043201b0404d6016564be/ZF192), and H. Hernan Moraldo and Google DeepMind's Cryptids project for the 173-state construction, contextual sharing and formal development. See the [third-party changes](https://github.com/google-deepmind/cryptids/tree/ab67d842db2f8a93efec9419fcdcb9ed19f495df/third_party/jamesyc_busybeaver) and the [Cryptids repository](https://github.com/google-deepmind/cryptids/tree/ab67d842db2f8a93efec9419fcdcb9ed19f495df) for earlier contributors. The two James Chang revisions above serve different purposes. PA184 supplies the ordinary arithmetic comparison and earlier proof-search techniques.

The supplied table is a modified descendant. Earlier logical constructions already exploit the distinction between a numerical formula and the same number as a fresh variable name. The specific use here puts that number inside the short modal rule and obtains exchange at refutable labels. It retains the unary arithmetic engine and window method. It changes the calculus, stack word, scheduler routing and finite control, including shared decoder rows. The point target, use of the formula's own number, two-stage witness argument, interpretation and actual literal checks are specified here. The transition table is the authoritative input. Search programs, intermediate machines, construction heuristics and historical build outputs are omitted. Review does not require reproducing a search. No source attribution implies endorsement of this result.

## Notices and selection

The [MIT](logic/licenses/MIT.txt) and [Apache 2.0](logic/licenses/Apache-2.0.txt) notices accompany the covered materials. The table and register implementation differ from the earlier machines. The propositional templates in [OwnCore](logic/OwnCore.lean) adapt the Cryptids material and import the supplied [FOLCore](logic/FOLCore.lean). Copyright and change notices are retained. These files describe the earlier proof systems. The updated command stream and its proof are in [the current construction](../DIRECT.md).

This source selection is for reading. It omits the PA184 paper, its dependency tree, the full Foundation library, historical build scripts and binaries. No full machine proof in a proof assistant is included. The upstream license texts record obligations for their respective material. No blanket relicensing or upstream certification is asserted.
