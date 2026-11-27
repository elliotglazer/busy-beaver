# PA184 manuscript 2.0 review candidate

November 27, 2026. [Complete TeX manuscript](pa184-v2.tex) · [Applications and reproduction](INVENTORY.md) · [Findings and review](FINDINGS.md).

Theorem 1 gives a paper argument in ordinary first-order PA for the equivalence of blank-tape nonhalting of the literal 184-state two-symbol machine and Foundation Peano's ordinary consistency sentence. The target and active mathematical base are PA. The explicit witness comparison in Appendix C extends the operational part to primitive recursive arithmetic. The exact ordinary consistency equivalence in PRA remains a distinct open audit.

Sections 1–4 specify the table, the source program, the native proof calculus and the scheduler. Section 5 proves the all-value command implementation. Sections 6–8 translate the ordinary refutation checker through a definable arithmetic interpretation and restricted native logic. Section 9 emits original Foundation proofs in the opposite direction. Section 10 composes the witnesses. Appendix A prints all 368 transitions, Appendix B gives an optional conversion from the historical verifier, and Appendix C states the metatheoretic bounds.

Authors' candidate source is 128,061 bytes, SHA-256 `e481ca91389590603275fc6c3a5984ed6d618be7b85837ada48d9b0add870363`. The table printed in Appendix A was independently parsed within assembly testing into the original canonical LF representation, SHA-256 `8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197`. Both independent research review and the final author pass are outstanding for the additional proof material listed in the findings. PDF verification, immutable commit and tag belong to the release coordinator. The separate 1.0 manuscript records the earlier conditional theorem.
