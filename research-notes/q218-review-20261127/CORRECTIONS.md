# Correction ledger

27 November 2026. These are corrections to this review's wording. They do not change the accepted obstruction or the new-machine acceptance requirements.

1. CADJ malformed-wire case. The first REVIEW.md draft said the newly constructed z is longer than both x and y. This is only true for x when x's wire is valid and retained. If x's wire is malformed, it is discarded, so z may be shorter than x, but x's lookup function is identically zero. In either case z is longer than y, has no self-key, and the complement/adjunction equations hold at u=z as well as every other u. The original q183 model description already handled malformed wires correctly. This correction belongs to the independent review's explanatory sentence.

2. Early halting in the phase contract. BOUNDARY.md initially described completing every phase through m. Its exact intended claim is: either halt earlier with a sound acceptance, or finish all phases through m within the polynomial bound. Only a successful finite prefix up to the first halt is constructed; no physical transitions are appended after the terminal state.

The final file manifest must be generated after both corrections are present.

