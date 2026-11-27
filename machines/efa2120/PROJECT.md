# EFA2120 release target

Version efa2120-efa-v3.0, 27 November 2026. Destination: private elliotglazer/busy-beaver.

The target is EFA1 proving ordinary Con(EFA1) equivalent to blank-tape nonhalting of efa2120.tm. EFA1 is the binary-power first-order theory specified in Part I of efa2120-complete.pdf, with all parameterized bounded induction instances and unrestricted ordinary first-order proof lists. The target is not consistency of a cut-free or bounded-proof-length fragment.

The final machine has 2,120 working controls, start 0, separate halt 2120 and binary blank tape in both directions. Each step writes one bit and moves one cell. Part II specifies the full rectangular history encoding, including the one-hot head and twelve control bits. Both witness translations are elementary and their correctness is proved inside EFA1.

The complete volume, both component TeX/PDF pairs, unchanged ordinary proof source, all compiler/checker inputs, FINDINGS.md and the source manifest are included. INVENTORY.md and the release record link the subsequent independent and coordinator reviews. There is no assumed consistency premise. No Lean or independent human verification is claimed; the complete ordinary-proof translators remain paper constructions. The historical EFA303 internal calibration remains outside the release.

Status is Protocol_A tracked author verification under edition 2 at protocols commit 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. No state minimality or current global-record claim is made.
