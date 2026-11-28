# Review of EFA1764

The coordinator compared the changed return decoder with the 1,887-state baseline. The raw program, checker, VM and 7,252-bit ROM agree. On working returns the old decoder makes an excursion to a cell already known to be zero. The fused decoder writes the new low address bit and joins the same suffix at the same head and tape. Boot and the halt branch retain their original behavior.

I reproduced the table and map. The checks passed for 15,488 emitter cases, 237 returns and 816 core windows, with a 106,149,059-step boot. A second program checked each of the 3,562 covered raw rows against the printed quotient. The deliberate write corruption was rejected. The semantic fixtures also passed.

A new full history of t steps gives an old one of at most 3t steps; an old history of s steps gives a new one of at most s. EFA can build both bounded rectangles. This closes the independent paper review of the new transfer. See [the original proof](TRANSFER.md) for the construction and [the inherited baseline review](../../evidence/direct-theory-review-20261127/ROOT-EFA1887-REVIEW.md).
