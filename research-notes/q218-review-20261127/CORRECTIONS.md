# Correction ledger

27 November 2026. These are corrections to this review's wording. They do not change the accepted obstruction or the new-machine acceptance requirements.

1. CADJ malformed-wire case. The first REVIEW.md draft said the newly constructed z is longer than both x and y. This is only true for x when x's wire is valid and retained. If x's wire is malformed, it is discarded, so z may be shorter than x, but x's lookup function is identically zero. In either case z is longer than y, has no self-key, and the complement/adjunction equations hold at u=z as well as every other u. The original q183 model description already handled malformed wires correctly. This correction belongs to the independent review's explanatory sentence.

2. Early halting in the phase contract. BOUNDARY.md initially described completing every phase through m. Its exact intended claim is: either halt earlier with a sound acceptance, or finish all phases through m within the polynomial bound. Only a successful finite prefix up to the first halt is constructed; no physical transitions are appended after the terminal state.

3. Finite language, not finite axiomatization. The first BOUNDARY.md used the phrase "finite smash presentation". It meant a finite signature, but could be read as asserting a finite axiom set. The corrected text explicitly uses the full bounded-induction scheme in the conventional conservative smash-language presentation S2=T2. It does not identify B with S1_2. Neither Parikh bounding nor the lower-bound part 3.1(1) of Pudlak's theorem requires finite axiomatization. The finite-axiom hypothesis appears in the unused upper-bound part 3.1(2). B-PRESENTATION.md records the exact source anchors and the definitional-expansion argument.

MANIFEST.json records the pre-presentation-clarification snapshot. MANIFEST-v2.json is the current snapshot after all corrections and the two supplements are present.

