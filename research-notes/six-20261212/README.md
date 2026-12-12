# Six smaller Busy Beaver machines

All six remaining target rows improved. The comparison is against the [December 12 search report](https://github.com/elliotglazer/busy-beaver/blob/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/Search-20261212.md). With the earlier 15 improvements, 21 of its 24 rows now have a smaller bound. This pass left PA, ZF / ZFC / NBG and the plain NF group alone.

| Theory | Previous | New | Saved | Evidence |
|---|---:|---:|---:|---|
| Zermelo set theory | 219 | **[212](Z212/Z212.tm)** | 7 | [Proof](Z212/README.md) · [Checks](Z212/verification.json) |
| ZF + a Reinhardt cardinal, without adding DC | 287 | **[285](Reinhardt285/machine.tbl)** | 2 | [Proof](Reinhardt285/PROOF.md) · [Checker](Reinhardt285/verify.py) |
| ZF + a Berkeley cardinal | 451 | **[450](Berkeley450/machine.tm)** | 1 | [Proof](Berkeley450/README.md) · [Independent audit](Berkeley450/AUDIT.md) |
| ZFC + I₃ | 276 | **[275](I3-275/machine.tm)** | 1 | [Proof](I3-275/PROOF.md) · [Algebra in Lean](I3-275/algebra/Bridge.lean) |
| NF + full Rosser Counting | 170 | **[169](AxCount169/machine.tm)** | 1 | [Construction](AxCount169/proof.md) · [Logical audit](AxCount169/LOGIC.md) |
| NF + CS, also ZFC with the finite Mahlo scheme | 181 | **[180](CS180/machine.tm)** | 1 | [Proof](CS180/proof.md) · [Checks](CS180/verified.json) |

These are upper bounds. For each indicated theory $T$, using its own ordinary consistency and the new state count $k$, the paper claim is

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
\forall b\;\neg\mathrm{Prov}_T(\ulcorner BB(k)=\dot b\urcorner).
$$

Here $BB$ measures the maximum first-halting time from the two-way blank binary tape. State 0 starts. The halt label is excluded from the working-state count. In the two-column Reinhardt table each line is a state, the columns correspond to bits 0 and 1, and `---` is the halting transition. The other tables give state, read bit, written bit, direction and next state. The NF + CS table has two syntactic halt transitions. State 0 reading 1 cannot occur because the tape starts blank and no edge returns to state 0.

The 169-state Counting result also gives a conditional Zermelo bound assuming consistency of NF + Counting. The 212-state bound needs only Zermelo consistency over EFA. The 180-state result for the finite Mahlo scheme uses an axiom for each finite level. It makes no assertion here about the theory with just one fixed level.

## Replay

Use Python 3.10 or newer with assertions enabled. From this directory, run `python -B verify_all.py --tables-only` to check [the manifest](SHA256SUMS), state counts, transition coverage, graph reachability and halt entries against the [saved replay](replay.json). This step needs only the checked-in files.

For the full comparison, follow [the input instructions](INPUTS.md) and run `python -B verify_all.py --nf-dir /path/to/verification --reinhardt-source /path/to/reinhardt-287-336-milestones`. This checks all six certificates and compares the complete report with the saved replay. The scripts use the standard library. No network is needed after obtaining the inputs.

The [audit](AUDIT.md) explains the tests, gives the separate Lean command and records the mathematical dependencies. The finite replays do not by themselves prove numerical independence. Only the I₃ algebraic replacement has a new Lean proof in this packet. The full numerical arguments remain at paper level.
