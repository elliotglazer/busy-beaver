# ZF with a Reinhardt cardinal in 273 states

[Proof PDF](reinhardt273.pdf) · [LaTeX source](reinhardt273.tex) · [Transition table](machine.tbl) · [Extended TNF](machine.tm) · [Layout](layout.json) · [Regenerator and checker](verify.py) · [Replay](replay.txt) · [SHA-256 manifest](SHA256SUMS)

The 273-state blank-tape machine has 545 ordinary transitions and a single halt at state 44 on zero. All working states are graph-reachable. Its multiline table has SHA-256 `b9284514f0a66fca7a961554b35a0e42fe7bfafa7275838d280ac6c283918995`.

Let $T$ be first-order ZF with a designated total nonidentity elementary self-embedding of the universe. Elementarity is a scheme for pure formulas. The predicate for the graph is allowed in Separation and Collection. There is no axiom of choice or dependent choice. For first-halting-time Busy Beaver the paper proves

$$
\mathrm{EFA}+\mathrm{Con}(T)\vdash\forall b\,\neg\mathrm{Prov}_T(\ulcorner\mathrm{BB}(273)=\dot b\urcorner).
$$

The two arguments used are an elementary translation from a supplied machine halt to an ordinary $T$ refutation, and a fixed proof in $T$ that nonhalting implies $\mathrm{Con}(T)$. The arithmetic argument and the general register and model interpretations are paper proofs. The executable checks cover the exact table, its source binding, and finite proof-printer tests. They do not prove consistency, minimality or an equivalence in EFA.

## Main change

The old separate graph functionality conjunct can be recovered from preservation of one pure formula. Give the two input slots equal values and the independent output slots any two proposed images. Preservation of $v_0\subseteq v_1$ in each order and Extensionality make the images equal. Its formula code is 957528259. The two-sided congruence rule for the graph remains available. Nonidentity is written with **distinct labels** as $\neg\forall v_h\forall v_a(\neg J(v_a,v_h)\to v_a\ne v_h)$. In the quotient this supplies an actual missing pair $(x,x)$.

The order of the remaining conjuncts and the orientation of some equivalent formulas were chosen together with a dictionary of reusable operation sequences. A simulated annealing search used shortest-path parsing to score dictionaries. A second dynamic program chose parentheses compatible with the decoder's bound on consecutive left branches. Reusing the old physical subtrees and retaining only reachable states gives 158 old states and 115 new ones. Verification uses the literal winning layout. Repeating the search or installing a solver is unnecessary.

## Reproduction

Use Python 3.10 or later with assertions enabled. Obtain [maxilism’s verification package at revision 105a508ab](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) with its original LF bytes. From this directory run

```sh
python -B verify.py PATH-TO/reinhardt-287-336-milestones
```

The optional flag `--emit EMPTY-DIRECTORY` writes both regenerated encodings. The directory must already exist. The pinned input manifest and every listed file are checked before importing modules.

In the multiline table the unique halt is `---`. In extended TNF it is `0RZ` here and in the 285-state predecessor, while the 287-state input uses `1RZ`. These representations agree through the counted first halting step. They need not leave the same bit on the halted tape. The positive controls use supplied nonblank frames. The symbolic contradiction tests inject a negated test statement into the proof-word simulator only. Neither test changes the released machine.

## Checks and dependencies

At widths 30, 40 and 181, the predecessor machinery verifies all 5,968 sites. A separate width-64 traversal checks the exact physical selectors and destinations. There are 3,524 increments, 2,422 decrements, 21 jumps and one halt. The changed region comprises 4,222 ordered instructions, each checked against a fixed local routine. The other 1,746 instructions agree with the predecessor up to the index shift. Both blank runs attain the specified clean frame at step 71,879.

This AI-assisted adaptation of [maxilism’s 287-state work](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones), © 2026 maxilism, follows [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It changes the calculus, operation order, layout, and checks. It builds on [the 285-state decoder](https://github.com/elliotglazer/busy-beaver/tree/main/research-notes/six-20261212/Reinhardt285), [the ordinary-consistency supplement](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/contextual-287-336-339.md), and [the numerical lemma](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/December-11-bounds.md). No endorsement is implied.
