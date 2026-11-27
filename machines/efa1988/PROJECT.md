# EFA1988 release target

Version efa1988-efa-v4.0, 27 November 2026. Destination: private elliotglazer/busy-beaver.

The target is EFA1 proving ordinary Con(EFA1) equivalent to blank-tape nonhalting of efa1988.tm. EFA1 is the binary-power theory specified in Part I of efa1988-complete.pdf, with full parameterized bounded induction and unrestricted ordinary first-order proof lists. This is not a restricted-proof consistency predicate.

The machine has 1,988 working controls, start 0, separate halt 1988 and two-way binary blank tape. Each step writes one bit and moves one cell. Part II fixes the full rectangular history, including its duration header, every tape and one-hot head row, and twelve control bits. Both witness maps are elementary with correctness proved on paper in EFA1.

This packet contains the complete 25-page volume, component TeX/PDF sources, all 61 clauses, exact compiler inputs, literal table, integer map, independent reviews, computational receipts and retained findings. The historical EFA303 calibration remains outside this result. No consistency premise, Lean certification, independent human verification, minimality or global-record claim is made. The ordinary-proof translators remain paper constructions.

Verification follows Protocol_A edition 2 at protocols commit 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. Status is tracked author verification, supported by independent agent review and coordinator replay.
