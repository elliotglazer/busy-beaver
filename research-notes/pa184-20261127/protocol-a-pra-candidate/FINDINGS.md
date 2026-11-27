# PA184 version 3.0 findings and author pass

November 27, 2026. This review concerns [pa184-pra.tex](pa184-pra.tex), SHA-256 `5aa0be05f9825833f1fded938a3038e9be59c3ca9ac205de4a5cf9214d6db960`. Its main assertion is the ordinary PA consistency comparison **in PRA**.

The [1.0 research history](../protocol-a/FINDINGS.md), [2.0 findings](../protocol-a-2.0-candidate/FINDINGS.md), [PRA follow-up findings F33–F36](../pra-research/INVENTORY.md) and [2.0 author report](../author-review/PA-2.0-AUTHOR-REVIEW.md) are preserved. Scope and hashes in those records apply only to the versions examined there.

| ID | Question and affected version | Resolution in this candidate |
|---|---|---|
| F37 | 2.0 identified the HFS bits with binary digits and relied on round semantics without proving the original bounded exponent test and the precise d+1 derivation cut-off. | Appendix D constructs the literal packed X,Y witnesses within y⁴, proves bitDef in both directions, and distinguishes d+1 recognition from existential computation stages with different parameters. Appendix E consumes the resulting exact Foundation checker. This repair supports both the PA comparison and its stronger PRA formulation. |
| F38 | The 2.0 PDF had long unbreakable path/URL lines; an initial 3.0 build then encountered a file identifier in math mode. | 3.0 uses xurl and nolinkurl for text paths and long hashes; its file macro uses a text box for math-mode identifiers. The final TeX digest above includes the fix. Final rendered PDF and layout inspection are tracked by the release coordinator. |
| F39 | A successful numerical replay, or a favorable separate review, does not alone establish the integrated PRA claim. | The author checked the statement, source and proof endpoints, exceptional cases and connecting arguments below; seven executable checks were rerun against the exact version. The separate independent reading and final release steps have their own scope. |

## Author review

I checked the title, abstract, Theorem 1, the four implications in its display, and the final equivalence in Appendix E against the integrated proofs. The main-text arithmetic proof constructs the translations in PA. Appendix C gives bounded positive witnesses for the machine/register/command/native comparisons inside PRA, Appendix D identifies the exact ordinary proof formula, and Appendix E establishes both proof-predicate implications with quantifier-free prefix products. Classical logic in PRA gives the announced negation equivalence.

I rechecked the literal tape coding, initialization, all-value address/selector frame, source/command boundary and bounds; the gate aliases, underflow, reset and early halt; finite-order collection and quotient congruence; first-order label freshness, both rewrites and separation/adjunction; all ten Foundation nodes, defaulted free-name environment and original induction supplier; and the reverse emitter's NNF, protected substitution, exact rule-9 tuple and singleton falsum. On the lower-base argument I examined original expDef bit digits, packed bounds, CSeq outputs and duals, the fixed proof stage against unrestricted changed-parameter graphs, the local syntactic inputs for congruence and induction templates, and the postorder checks. The actual induction hypotheses inside the metatheory are numerical predicates on bounded records. The object-level matrices stay syntax even for nonstandard inputs. No unresolved mathematical premise was found in this author pass.

The final replay passed on all seven checkers, with the wrong row, selector, source edge, protected copy, register branch, MP, dominance guard, odd exponent step, packed digit, fixed-stage cutoff and binder-depth/protection mutations detected as specified. The witness fixtures exercise 0/positive parameter counts and actual integer formula encodings up to 35,960,546 bits. The separate software evidence does not establish the unbounded assertions without the accompanying proof.

## Independent and release scope

The independent researcher reconstructed the 184-state literal and replayed all 6,776 window cases, 3,810 contracted edges and exact 44,181-step startup. The reader examined the main-text interpretation, register and native arguments, replayed the logic and register certificates, read both PRA supplements, and compared the source Exp/PPow2/Pow2/Bit, PRF/Seq/Fixpoint, exact ordinary predicate, finite axioms, protected syntax rewrites and ten proof clauses with the pinned source. The reader reported no mathematical mismatch. The independent graph-wrapper and control checks, PDF visual inspection and release bookkeeping get their own final coordinator record.

This author disposition covers the mathematical text and source replay at the stated hash. A final tagged release must include these records, the complete TeX and its checked PDF. The earlier candidate/source hashes are not reassigned to the later proof.
