# Ordinary PRA consistency on a binary blank tape

Manuscript 1.0, November 27, 2026. The machine has 10,832 working states and 21,664 prescribed transitions. The tape is two-way infinite and initially zero, the head starts at cell 0 in state 0, and the terminal label is 10,832. The table's SHA-256 is 72896f59552bebbab3c4cd90fa29486cc29a1bf53bb88d8ab81f5982bf65a95f.

The paper proves in classical first-order primitive recursive arithmetic that the absence of a literal flat halting history for this table is equivalent to ordinary Con(PRA). Ordinary proofs use every finite primitive-recursive function description, standard first-order logic with equality, the defining equations, successor axioms and quantifier-free induction with arbitrary parameters. The first-order proof list and both witness maps are specified in the assembled manuscript. The machine uses no additional tape symbols or preloaded program.

[Self-contained manuscript](pra10832.tex) · [PDF](pra10832.pdf) · [Literal table](rom/ordinary-rom.tm) · [Applications and inputs](APPLICATIONS.md) · [Findings and limitations](FINDINGS.md) · [Machine receipts](rom/receipt.json) · [Source and artifact pins](MANIFEST.json).

The inlined implementation and a second stack layout are retained as baselines. An earlier 243-state machine checks a different, equational calculus whose full PRA-internal application remains open in this investigation. Its status and a constructive Herbrand lemma are recorded separately. The user authorized archival in the private elliotglazer/busy-beaver repository. The project coordinator handles remote commits, tags and final Protocol A review status.
