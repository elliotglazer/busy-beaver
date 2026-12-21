# Primitive recursive arithmetic in 144 states

**[Paper](PRA144.pdf) · [LaTeX](PRA144.tex) · [Machine](machine.tm) · [Independent audit](audit.md)**

On a blank two-way binary tape, the [table](machine.tm) uses states 0 through 143 and halts upon entry into state 144. The transition into halt counts as a step. For ordinary proof codes with unrestricted cuts, the paper proves

$$
\mathrm{EFA}\ \vdash\ \mathrm{Div}(M_{144})\longleftrightarrow\mathrm{Con}(\mathrm{PRA}).
$$

For each of PRA, $I\Sigma_1$, $\mathsf{RCA}_0$ and $\mathsf{WKL}_0$, separately, EFA plus consistency of that theory proves that it proves no numerical upper bound for $\mathrm{BB}(n)$ for any $n\ge144$. In particular it cannot prove an exact numeral value. The argument uses the [arithmetic interpretation and internal consistency implications for PRA145](https://github.com/elliotglazer/busy-beaver/blob/c8dccccc186b24ca6ac2bc5ded30d0e149076335/research-notes/pra145-20261221/PRA145.pdf). The new table encodes exactly the same [nine rules](word.txt).

## How the state was saved

Merge old state 131 into 78. Both go to 77 on zero. On one, state 74 reads a neighboring bit to distinguish the two callers. It can still do its own work by going through 102. In the [signed layout](selected.layout) this identifies labels 12 and 44 and changes one other wire. The two layouts differ on three physical transitions after the renumbering. The new routes each take three, five or seven steps, with the same net effect on state, head and tape. The startup grows by $495\cdot4=1980$ moves. The maximal number of window moves per subsequent phase stays at 351.

## Reproduction

From this directory with Python 3.10 or later and assertions enabled, run

```sh
python -B -I -S verify.py
python -B -I -S check_pra144.py
```

Each script independently recovers the old table and checks its published digest. To compare directly with a local copy of [the previous directory](https://github.com/elliotglazer/busy-beaver/tree/c8dccccc186b24ca6ac2bc5ded30d0e149076335/research-notes/pra145-20261221) append its path to the first command and append a dot followed by that path to the second.

* [verify.py](verify.py) checks the simulation from the raw transitions. It keeps individual register positivity masks. Its 140,160 triples share 2,808 traversals, with 75, 42 and 27 exceptional calls from 74, 78 and 131.
* [check_pra144.py](check_pra144.py) rebuilds the table from the layout, compares both controllers, checks [the replay data](replay.json) and tests deliberate faults. Its additional check counts every incoming graph arc separately, including both branches of each test. These 3,006 phases have 81, 44 and 30 calls respectively. The different totals reflect how the checks group inputs.

The scripts verify finite calculations. The unbounded simulation and metamathematical results are paper proofs. [SHA256SUMS](SHA256SUMS) covers every other file in this directory.
