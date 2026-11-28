# PA184 decoder search

PA184 remains the smallest direct ordinary PA consistency machine supported by the releases examined. The paper at tag `pa184-pra-v3.0` proves in PRA that blank-tape nonhalting of this particular table is equivalent to the absence of an ordinary PA refutation. The table has 184 working states and SHA-256 `8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197`. Stronger theories extending PRA inherit this PA equivalence. Replacing PA on the right by a stronger theory would require a separate proof. [Release and paper](../../releases/pa184-pra-v3.0.md)

The release's finite implementation check already collects rows from the blank startup, address dispatch, register returns, and protected native register code. The resulting quotient uses all 368 rows. Starting at physical address site 22 and following both register branch outcomes reaches all 2,966 sites, so this graph traversal retains all 6,776 entry and return cases. It overapproximates actual register valuations.

| Search | Scope | Result |
|---|---|---|
| Tape neighborhoods | For each radius 1 through 6, close the blank initial window under both incoming boundary bits. The largest closure contains 303,703 state/window pairs. | All 368 rows occur in each overapproximation. |
| Same-tape trajectory joins | For each pair of working states, run at most 24 steps from the same head position on selected binary tapes. Require some common state, head position and tape along both paths on each sample. | Every pair has a counterexample to this bounded join criterion. |
| Redirect one state | For each of 151 eligible states, redirect every incoming edge to each of the other 183 states. | None of 27,633 assignments passed. |
| Merge two states with exchanged rows | For each unordered pair of eligible states, redirect the higher state to the lower. Independently try the two ways to keep the zero row of one state and the one row of the other. | None of 22,650 assignments passed. |

Both decoder searches preserve state 0, the decoder root, the native register states and their destinations. Each changed case must reach its prescribed endpoint within 360 steps with the expected final window, head and state. A changed startup must reach exactly the published full tape, head and state at step 44,181. The mixed-row search tests both changes together, even when neither change would pass alone. It does not enumerate neutral first edits at a third state. The counts refer to assignments, which can produce identical tables.

These checks leave open shorter machines with a different startup duration, register encoding or address layout. A source-level next experiment is to reassign the 52 relocated macro addresses and synthesize their decoder together, then replay all source control edges against that layout.

Run `node decoder.cjs` and `node hybrid.cjs` for the two decoder searches. They use the sibling release checkout. Run `python search.py` and `python join.py` for the tape tests. The JSON receipts are `decoder-search.json`, `hybrid-search.json`, `search.json` and `join-search.json`. The generated `candidate.tm` is byte-identical to PA184.
