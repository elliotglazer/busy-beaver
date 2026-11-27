# PDF visual review

The frozen manuscript has 15 letter-sized pages. All pages were rendered through Poppler and reviewed as a contact sheet; pages 1, 4, 5, 10 and 15 were also inspected at page scale. The final one-numeral section-reference correction was re-rendered on page 8. No clipped text, overlapping math, missing characters or overflowing formulas were found. TeX reports no overfull or underfull boxes in the final build.

The SHA lines fit. The ordinary-calibration argument and its proof templates are legible. The complete 61-clause appendix ends on page 15; the order-definition row uses the explicitly defined equivalence/existential abbreviations to fit within the margin.

`layout.json` records every page's glyph bounds: global x=72.00 to540.02 points, and bottom≤752.00 points including page numbers. `check_pdf.py` regenerates these metrics and the contact sheet from rendered page PNGs. Preview PNGs, including an obsolete page16 preview from an earlier draft, are excluded from the release manifest. The PDF itself is pinned by SHA256SUMS.json.