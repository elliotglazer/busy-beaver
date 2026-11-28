# PRA235 verification status

The complete [PRA235 manuscript](pra235/pra235.pdf) and [literal table](pra235/machine.tm) specify ordinary first-order PRA proofs and full blank-tape histories. The coordinator reran the two candidate-specific checkers. The 5,117 source and branch cases agreed with the frozen symbolic transcript. A separate literal replay checked the 128,812-step blank startup, the first complete source frame and the sparse-to-dense state map. Both semantic and transition mutations were rejected.

The new history bound in the paper includes the extra 108 initial moves, 542 symbolic ticks per source case at most and the resource bound for the unchanged boxes. The older 236-state transfer supplied the ordinary witness comparison. The 235-state author packet and its status record are preserved. This replay verifies its finite construction. There is no new end-to-end formalization or independent review of all predecessor mathematics.

The latest [eleven-cell invariant search](window-search/receipt.json) admitted all 470 rows. All 27,495 two-state merge attempts failed within this class. The best table from this search remains the starting PRA235.


A second search scored 11,339 pairs of decoder rotations following 105 distinct neutral first rotations. Three distinct smaller tables preserved source control flow and startup. Each failed the same physical branch at instruction 969. [Search receipt](rotation-search/screen-results.json)
