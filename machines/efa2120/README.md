# EFA2120 verification packet

This packet supplies an actual blank-tape, two-symbol Turing machine with 2,120 working states. Its written proof establishes, in the frozen binary-power presentation EFA1, equivalence between ordinary Con(EFA1) and nonhalting of this machine. The consistency predicate permits unrestricted ordinary first-order proofs. A halting witness is a full literal tape-history rectangle.

The 61-clause ordinary proof system and its syntactic proof maps are unchanged from the published EFA9840 construction. The new implementation uses one parameter pool and four fixed literal-push phrases. It reduces the published EFA2779 machine by 659 states. It does not use the unfinished 303-state internal calibration.

## Exact artifacts

- efa2120.tm: 4,240 literal transition rows; start 0, working controls 0 through 2119, terminal 2120.
- Table SHA256: 40411067e94a80ab8884fb3d3ea31005d4af41bfa2fc4820d422beeb651547ab.
- efa2120-complete.pdf: complete 24-page bound proof volume.
- efa2120.tex and efa2120.pdf: new implementation proof and elementary witness bounds.
- ordinary-proof/: byte-identical original proof, its 61-clause appendix, and source grammar.
- certificate.json: complete finite map from the raw 2,534-state implementation to the literal 2,120-state table.
- coding.json and rule-image.bin: exact fifteen-codeword image and its expanded records.
- PROVENANCE.json and SHA256SUMS.json: source origins and physical file hashes.

The history convention uses twelve control bits, a one-hot head location and every tape row on [-t,t]. The ordinary first-order theory and proof coding are defined in Part I. The final table and its history convention are defined in Part II. Historical machine counts and bounds printed in Part I are not the final-machine definition.

## Reproduction

From this directory, using Node 24 and its standard library:

    node build.mjs
    node verify-semantics.mjs
    node verify-physical.mjs

These rebuild the exact table and receipts without referring to files outside this packet. The build fixes the four literal phrases and block width 14. It does not search for further optimizations.

With Tectonic:

    tectonic efa2120.tex --keep-logs
    tectonic efa2120-complete.tex --keep-logs

The bundled PDFs contain all mathematical text. qa_pdf.py is a workstation QA helper that uses the installed Python/PDF tool paths; it is not a premise of the theorem. assemble.py records the archival copy operation and depends on the original local source path; ordinary reproduction uses the copies already present and need not run it.

## Verification

The literal build has 136 stack instructions, eleven stacks, 7,529 ROM bits, an eight-bit instruction address, and 7,541 initial logical file symbols. Cold startup takes 1,212,785 literal steps.

The semantic verifier checked:

- All 61 record expansions, comprising 4,422 primitive operations.
- 366 complete record postconditions and 732 bad-head or truncated-input rejections.
- 180 direct parameter-pool restorations, 24 parse/suffix cases, and an empty-parameter clause.
- All ten original EFA certificate fixtures, including parameterized bounded induction, with bad-goal and truncation controls.

The independent physical simulator checked 34,816 entry windows, 252 feasible returns, 816 live core windows, and every startup step. Its 4,308 marked row equations cover all 2,120 final working classes and one halting row. The independently produced and builder-produced masks coincide, SHA256 d3d41ddc7690e872aa37a16a3ca3ae046637074b262dac60ee05be1dd57adfe2. The full compiler also checks 1,408 binary windows, 596 graft equations, and three corruption controls.

The original independent physical source and receipts are retained in independent-review/. Their historical relative imports describe the reviewer's original workspace. verify-physical.mjs is the local-input adaptation and can be replayed here. source/Z1757-donor-proof.tex is retained for provenance only; its Z-specific numbers and theorem are not EFA claims.

## Internal bounds and limits

The new proof gives fixed polynomials M(L), T(L), U(L) for a trial, then the bound

    t(L) = 1212785 + 2^(L+1) U(L)

for reaching any supplied certificate. Its complete history code is less than 2^(20(t(L)+2)^2). The reverse bounded expansion uses

    D(t) = 1212785 + 100(t+2)(7541+t+40).

All verification invariants are bounded formulas once these arrays are bounded. This preserves the EFA-internal ordinary consistency equivalence. No PRA theorem is used as a substitute for the internal argument.

This is a written proof with independent finite replay and mathematical review. It is not Lean-verified. The full ordinary proof translators remain specified and justified on paper, as in the published baseline. This packet does not assert Con(EFA1).

All previous EFA releases and the frozen PRA243 review remain unchanged. No file here has been uploaded by this lane.
