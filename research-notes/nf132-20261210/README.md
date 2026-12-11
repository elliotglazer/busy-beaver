# Pure NF and a 132-state binary Busy Beaver machine

**Research note for discussion.** For the complete finite replay, run `python3 -B check_all.py` in this directory with Python 3.11 or later. Only the standard library is required. Use an interpreter with assertions enabled. The entry point checks the manifest, simulates the entire blank tape against the stated configurations and runs the separate program verifier. A changed initial action is used as a negative control. No network access or file writes are needed.

**Proposal for review.** In classical ZFC, assume ordinary syntactic consistency of Quine's pure New Foundations (NF). For each standard n ≥ 132 and each standard natural number M, the proposed conclusion is that NF cannot prove the numeral bound BB(n) ≤ M. BB measures running time from an all-zero two-way tape. The minimum remains open.

The construction uses a genuine blank start. It shares control for two register restorations and changes how the program disposes of a failed comparison. The extra arithmetic instruction fits in the smaller binary controller.

## Review materials

* [machine.tm](machine.tm) gives all 264 actions. Each row lists source state, read bit, written bit, direction and destination. Start in state 0 at cell 0. States 0 through 131 work. Entry to state 132 halts and counts as a move.
* [verify.py](verify.py) rebuilds the arithmetic program and checks the finite evidence against the exact table. [expected.txt](expected.txt) gives the recorded output with the display heading standardized.
* [REVIEW.md](REVIEW.md) gives the argument, the changes from the 133-state proof, the imported results and the outstanding review obligations. The relevant earlier proofs are in `predecessor/`. The public 177-state archive remains an external input. The Python checks use only the supplied files.
* [SHA256SUMS](SHA256SUMS) lists all other files by digest.

## Reproduction

Use Python 3.11 or later with assertions enabled, from the directory containing these files. Only the standard library is needed. The first command is optional on systems without GNU sha256sum.

    sha256sum -c SHA256SUMS
    python3 -B verify.py
    python3 -B verify.py --mutate

The shorter run omits the final line of the expected output. The longer run also checks three single-action changes at each of 264 entries. Passing these tests supplies evidence about the finite implementation. The file induction, proof enumeration, interpretation and incompleteness argument require mathematical review.

## Attribution and status

GPT-6.3-Astra performed the AI construction, programming, mathematical analysis and drafting. Separate AI readers checked the physical interface with a second implementation and examined the arithmetic change on paper. The second implementation shared the earlier arithmetic graph. These checks do not establish independent human review. No human verification or complete machine-checked proof of the 132-state claim is claimed.

The construction builds on the earlier 133-state work. R. Gutin supplied the 159-state architecture. R. Gutin, E. Glazer and contributors supplied the 177-state verification and interpretation on which the logical argument draws. The earlier archives retain their authorship, source notices and dependency records.

## Separate consequence for Peano arithmetic

[The PA corollary](PA-COROLLARY.md) concerns this same table. It uses the Holmes–Wilshaw pure NF model result as an extra external input in ZFC. No such theorem is needed for the NF claim under Con(NF). Neither statement claims a minimum.

## Scope of the source selection

The dated supporting material is credited to its original authors. The [written argument](REVIEW.md) specifies the imports. Earlier formal results concern their own tables. No 132-state kernel build or independent human audit is asserted. The local finite replay includes an independently written direct tape reader. The PA application and documentation were also developed with GPT-6.3-Astra under human direction.
