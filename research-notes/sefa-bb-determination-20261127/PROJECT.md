# SEFA papers on numerical Busy Beaver determination

For the ten SEFA rows, the target is a theorem of elementary arithmetic with totality of the coded binary tower, starting at one. The left side is ordinary syntactic consistency of T. The right side says there is no pair (b,p) such that p is a T-proof of the runtime Busy Beaver equality at the specified state count with the particular numeral b inserted. In a set theory the choice of arithmetic interpretation is part of the statement.

The direct project entries are SEFA322, PRA235, PA184 and Z1480. The prototype uses Chang's ZF192 for ZF and ZFC. The inventory also covers the archived NF173, NF+AxCount182, NF+CS197 and both C₀198 tables. Working states count binary machines on a two-way blank tape with a separate halt control.

The common paper proves a uniform numerical transfer under two machine-specific hypotheses. The individual papers supply or qualify the hypotheses for their own codings. A proof in the object theory and a proof-witness transformation in the weak metatheory are separate obligations. Each conditional theorem in this packet retains its stated assumptions. These are mathematical paper arguments.

The repository for the evidence is elliotglazer/busy-beaver. The machine directories contain the exact transition tables. The independent script binds twelve literal files to their state counts, start states and unique terminal states, and rejects duplicate rows. Its results concern the input tables. Prior mathematical proofs and implementation replays are cited in the manuscripts. Third-party publications are referenced at their pinned locations.

## Publication and inputs

Release destination: the designated elliotglazer/busy-beaver repository. The theory rows, machine bindings and each chosen arithmetic interpretation appear in the [proof inventory](EVIDENCE.md). The [current index](README.md) identifies final manuscripts and reviews. Earlier conditional drafts are retained for provenance; later supplements and the findings ledger record their dispositions. V15 is a privately supplied mathematical manuscript and is cited by edition, exact hash and named statements. This release does not redistribute it. The NF + CS statement is conditional on its two stated PRA comparisons. Other machine-dependent paper inputs and inherited contracts are identified by row. The release does not assert state optimality or kernel verification of these new metatheorems.

## Q and EFA in their own metatheories

For the fixed classical proof presentation of Robinson Q, let SH(M,D) be the generic segmented-circuit verification relation in the Q paper, applied to the blank two-way binary machine M with 75,239 working states. The target is a sentence of B = IΔ₀ + Ω₁, with unbounded quantification over proof codes and diagrams. B proves Con(Q) ↔ ¬∃D SH(M,D). SH uses the same transition relation as the literal table. In the standard model each accepted finite diagram describes an ordinary finite computation. Constructing a full rectangular history for every internal diagram in B is a separate, open problem. This row asserts a machine calibration. [Q manuscript and evidence](q/README.md)

For EFA use the ordinary unrestricted first-order proof predicate for the exact EFA1 presentation in the paper. With the fixed 1,732-state machine M, let H(M,h) assert that h is a complete rectangular blank-tape history ending at the first halt. The paper has two targets in EFA itself: Con(EFA) ↔ ¬∃h H(M,h) and Con(EFA) ↔ ¬D₁₇₃₂(EFA), with D the proof-of-a-numeral predicate of the common manuscript. Both implications quantify over the actual internal codes of the base. [EFA manuscript and evidence](efa/README.md)

The release contains thirteen current TeX/PDF manuscripts: the common theorem, ten SEFA applications, and these two papers. Additional source papers kept with machine evidence belong to the provenance of the current results. Each table count excludes its separate halt control. All research notes, hash manifests, literal tables and computation commands for the two additions are accessible through their paper indexes.
