# PRA243 release target

Version pra243-pra-v2.0, 27 November 2026. Private destination: elliotglazer/busy-beaver.

The target is PRA proving that ordinary syntactic Con(PRA) is equivalent to nonhalting of research/pra243/native/machine.tm. The exact source uses full first-order logic with equality, finite descriptions of all primitive-recursive functions with their assigned arities, defining and successor axioms, and quantifier-free induction with all parameters. Ordinary proof intermediates may have arbitrary quantifiers. Nullary descriptions and parameter-free induction are included.

The literal binary machine has working controls 0 through 242, initial control and head 0, separate halt control 243, and a two-sided all-zero tape. Every row moves exactly one cell. A history contains every single physical transition, with the whole finite tape rectangle [-t,t], signed head and state at each of t+1 configurations. The exact ordinary proof and length-prefixed history codes are in Section 1 of the complete manuscript.

The manuscript is research/pra243/protocol-a-candidate/pra243.tex and .pdf. The candidate's PROJECT, APPLICATIONS, FINDINGS, and MANIFEST records remain unchanged. Subsequent review is recorded in this release's coordinator and independent-review files. The source table, five native inputs, 48 candidate files and three drafting inputs are all byte-bound. Supplementary author proof-producing audits are preserved under the research-notes directory.

There is no conditional consistency premise. The theorem gives two PRA-verifiable primitive-recursive witness maps; neither consistency nor nonhalting separately is asserted to be a theorem of PRA. The argument constructs syntactic proof transformations and uses explicit primitive-recursive execution bounds. No unbounded truth predicate or universal evaluator for indexed primitive-recursive functions is a premise.

Protocol_A edition 2 at protocols revision 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb governs this release. It is tracked author verification plus the stated agent review, not Lean or independent human verification. The full uniform ordinary-Hilbert translator is a mathematical construction, not completed executable software. No state minimality or current global-record claim is made. Q retains B = IΔ0+Ω1 and is unaffected.
