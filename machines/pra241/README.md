# PRA241 ordinary consistency candidate

The 24-page integrated paper proves the proposed PRA-internal equivalence between ordinary Con(PRA) and nonhalting of the included literal 241-state table. It prints the six decoder edits, proof of the 243-to-241 quotient, full register-site semantics, physical bounds and ordinary proof transformations. Independent review of this new table is pending.

From the pra241 directory run:

    python -B ../pra243/check_seeds.py
    node ../pra243/register_check.cjs
    python -B check.py
    python -B negative.py

Use stock Python and Node with assertions enabled. The latter two check 482 dense working rows, six exact changes to the original sparse table, all 5,117 symbolic dispatch cases, both 128,704-step blank startups and a deliberately corrupted accepting row. The paper expands every symbolic case into actual flat physical histories. The unchanged source-level proof is included in full.

Optional: run python -B build_paper.py and compile pra241.tex twice with pdflatex. The predecessor TeX is supplied solely as the reproducible source of the revised manuscript.
