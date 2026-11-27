# PRA241 release target

Version pra241-pra-v3.0, 27 November 2026. Private destination: elliotglazer/busy-beaver.

The target is PRA proving that ordinary syntactic Con(PRA) is equivalent to nonhalting of pra241/machine.tm. The ordinary proof system includes unrestricted first-order logic with equality, all finite primitive-recursive function descriptions with their arities, defining and successor axioms, and quantifier-free induction with all parameters. Quantified intermediate formulas, nullary descriptions, and parameter-free induction remain allowed.

The literal machine has working controls 0 through 240, initial control and head 0, separate halt control 241, and a two-sided all-zero tape. Every transition writes a bit and moves exactly one cell. Histories record every physical step. The exact proof and history coding conventions and the primitive-recursive witness transformations are in the complete pra241/pra241.tex and PDF.

The integrated manuscript retains the complete ordinary-PRA argument from the accepted PRA243 release, with the new six-row edit and two-class quotient proved in its final sections. There is no assumed consistency or nonhalting premise. Neither Con(PRA) nor nonhalting alone is asserted to be a theorem of PRA.

Protocol_A edition 2 at protocols revision 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb governs this release. Status is Protocol_A tracked author verification, with independent agent review and coordinator review. No Lean or independent human verification is claimed. The full uniform ordinary-proof translator is a mathematical construction, not completed executable software. No minimality or global-record claim is made. Q retains the different B = I-Delta0+Omega1 target.

The original candidate README and MANIFEST remain unchanged, including their historical pending-review wording. RELEASE.md, INVENTORY.md, FINDINGS.md and the tagged release record state the subsequent verdict and exact evidence.
