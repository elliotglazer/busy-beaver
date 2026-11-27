# PRA241 release

The [241-state table](pra241/machine.tm) and [complete 24-page paper](pra241/pra241.pdf) support the paper result that PRA proves ordinary Con(PRA) if and only if this machine does not halt from blank. The [TeX](pra241/pra241.tex) includes the entire ordinary-consistency argument and the new physical transfer.

Status: Protocol_A tracked author verification, with [independent agent review](../../evidence/pra241-independent-review-20261127/PRA241-REVIEW.md) and [coordinator review](../../evidence/direct-theory-review-20261127/ROOT-PRA241-REVIEW.md). The original candidate files retain their earlier review labels as provenance. No Lean or independent human verification is claimed.

The table has 482 rows, start 0, separate halt 241, and SHA256 7da395ee134e50b7c323fdb335e220ffbd5193a61f1469546e95094b849eaf33. Six decoder rows change from PRA243. A complete two-class quotient then removes two controls. All source-defined contracts still hold; the changed decoder is not claimed to match the old one step for step.

See [target](PROJECT.md), [inventory](INVENTORY.md), [findings](FINDINGS.md), [release record](../../releases/pra241-pra-v3.0.md), and [portable replay](../../archive-tools/verify-pra241-release.py). Prior releases remain intact.
