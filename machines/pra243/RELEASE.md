# PRA243 release

The [243-state table](research/pra243/native/machine.tm) and [complete 24-page paper](research/pra243/protocol-a-candidate/pra243.pdf) support the paper result that PRA proves ordinary Con(PRA) if and only if this machine does not halt from blank. The [TeX](research/pra243/protocol-a-candidate/pra243.tex), exact proof and history conventions, all original candidate files, and drafting inputs are retained unchanged.

Status: Protocol_A tracked author verification, with independent agent review of the ordinary calibration and coordinator review of the full composition. No Lean verification is claimed. The manuscript retains its candidate-0.1 review wording as historical provenance; [the release record](../../releases/pra243-pra-v2.0.md) records the completed subsequent review.

The table SHA256 is 1a6dfa35fc90332e7044f9f524ec2711928eb9f65aae6d4f06b2bf3d5f2d532d. It has 486 rows, initial state 0 and separate halt label 243. See [PROJECT.md](PROJECT.md), [coordinator review](../../evidence/direct-theory-review-20261127/ROOT-PRA243-REVIEW.md), [independent review](../../evidence/pra243-independent-review-20261127/REVIEW.md), and [portable replay](../../archive-tools/verify-pra243-release.py).

The former PRA10832 direct-search result remains separately tagged. No lower-state experimental table inherits this release's result without its own checks.
