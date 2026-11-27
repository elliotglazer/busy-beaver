# Additive acceptance of the any-machine companion notes

27 November 2026. This note adds file-bound acceptance without changing earlier frozen results.

Reviewed:

- q218-interface-20261127/ANY-STATE-UNARY-DETECTOR.md, SHA256 dfaf15b71be04fcd245bf550f6987c2783bf82744221ec0f6df1c3d0e476047d.
- q218-baseline-20261127/ANY-MACHINE-PADDING-AND-FIXEDPOINTS.md, SHA256 b499ccac28593837c0692ff1316c545b1ab8c9b85cb91a796dbc426b7cefa728.
- q218-interface-20261127/FINITE-CONSISTENCY-DETECTOR.md, SHA256 970480e2294f0af6c2ba78b23ef48b0f08f2c7a98c6da3039c224c760030481b.

The generic bit-detector equivalence is accepted at conventional paper level with the bounded-code and literal-history details in ANY-MACHINE-REVIEW.md. It does not assert a proof-output selector. In the detector-to-machine direction, a supplied p funds the stage |p|; an actual halting trace funds the unary input at its accepting stage.

The local-certificate corollary is accepted. Bounded Cert(c) and its soundness theorem must be independent of the long trace D. Parikh then bounds a Q refutation in |c|, and ordinary Q inclusion gives a B refutation. A numerical bound c<=poly(t) supplies the polylogarithmic reverse size needed for the earlier least-refutation contradiction. If the input to certificate soundness includes D, this conclusion does not follow.

The forced-padding corollary is accepted under its explicitly uniform internal lower bound. For each fixed C,d the claimed Pad relation must force |z|>C(|p|+1)^d above a fixed threshold. A conditional B-total padding theorem and Parikh would then bound every Q refutation below a fixed threshold. External consistency pays the finite check; the ordinary Con(Q)->Con(B) theorem and Goedel II finish the contradiction. This is not an exclusion of a polynomial alternate-witness transformation.

The finite-consistency certificate construction is accepted as conditional. V must have B-provable local soundness against every supplied Q refutation. The B+Con(Q) theorem of validity of F's candidate gives the other detector implication by classical deduction. A syntactic checker for ordinary proofs in a merely calibrated arithmetic theory does not automatically have this local soundness.

The claimed external finite-subtheory proof generator from an already calibrated, actually nonhalting M is accepted at paper level. It explicitly prints a polynomial-size negative computation prefix and its elementary local checks, then uses the fixed calibration derivation. Its finite arithmetic theory includes those fixed proof banks. This does not prove local reflection for that finite theory and does not give a polylogarithmic proof bound.

No unconditional any-state machine or all-machine exclusion is established by these notes.
