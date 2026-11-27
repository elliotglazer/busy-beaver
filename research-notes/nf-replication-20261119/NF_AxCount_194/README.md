# NF + AxCount in 194 working states

The two-symbol Turing machine in `candidate.tm` has 194 working states, 388 transitions, a separate halt state, and a blank initial tape. It halts exactly when the original ten-row Counting calculus derives its target equality (code 3).

## What changed

The register program has 3,443 instructions. Within each axiom batch it emits the ten original row families in a different order. The verification script compares the entire control graph of each row with the published 196-state source and checks the two outer regions instruction by instruction. The last emitted row is now the K axiom. Every instance of it can be recovered from an earlier batch, because it uses only two independent arguments. The Lean proof establishes soundness and constructs a proof word for each derivable conclusion in this order.

Starting from the repacked 196-state layout in `reference/layout196.tm`, 7 transition changes make `d:129`, `e:5` unreachable from the start. The complete old and new transitions are in `reference/redirects.json`. Replaying those changes, following reachable transitions and discarding unreachable states reproduces the submitted machine.

## What the theorems establish

| Theorem | Statement |
|---|---|
| `Counting194.halts_iff_original_goal` | The literal binary table halts on a blank tape if and only if the original calculus derives 3. |
| `Counting194.halts_iff_196` and `Counting194.halts_iff_199` | The literal machines have the same blank-tape halting behavior. |
| `Counting194.same_buildable_conclusions_196` and `Counting194.same_buildable_conclusions_199` | For every formula code, a proof word exists exactly when it exists in the corresponding older proof search. The proof word can change when the row order changes. |

The all-conclusions comparison uses Lean's propositional extensionality, classical choice and quotient soundness. The literal table-to-goal proof additionally uses eleven finite checks executed by the native evaluator. The unbounded simulation relates binary configurations to the register source for every subsequent step. Individual axiom audits appear under `lean/receipts`.

## Replay

Use Python 3, a C++17 compiler and Lean 4.35.0. From this directory run

```sh
python3 verify.py
python3 independent/run.py candidate.tm source.sites.json reference/counting196.tm --output replay.json
python3 lean/replay.py --lean /path/to/lean --jobs 4 --build lean-build
```

The independent C++ simulator checked 24 complete tape configurations at each of 3,443 instruction addresses (82,632 configurations and 50,541,177 binary steps). The initial axiom entry is at step 16,817. The exact source frame used in the Lean simulation is reached at step 57,607 on the blank tape.

| File | SHA-256 |
|---|---|
| `candidate.tm` | `b09780339627978563272865b52090922f0e93394a5e0f1fb8ecb5a0ee903144` |
| `source.sites.json` | `8061150fe59d1e478c2a61fafc3e5c3759abe02f4eca10a4c76f7553eb6000da` |
