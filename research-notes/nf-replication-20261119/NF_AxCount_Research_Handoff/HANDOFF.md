# NF + AxCount machine research handoff

**Verified starting point, 19 November 2026.** The machine in `data194/candidate.tm` uses 194 working states and two tape symbols. It has 388 transitions and a separate halt state. From a blank tape it halts exactly when the original Counting calculus derives the designated equality (code 3). The register proof search builds precisely the same set of conclusions as the 199-state version. The change to the order of axiom rows can change a proof's encoding.

## Start a search

Run this from the extracted directory with Python 3 and a C++17 compiler.

```sh
python3 search/continue.py --seed 1 --rounds 5000 --output candidate193.tm
```

The script compiles the search locally. It walks among decoder tables that satisfy the bundled phase scenarios, sometimes branching from previously visited tables. It targets states with few incoming transitions, tries alternative transition destinations and tape actions, and tracks which states remain reachable from `k:64`. A different seed explores another region. Mode 0 favors edits near the targeted state. Mode 1 also samples remote edits. A small number of rounds can finish without finding a smaller table. Every new candidate is checked with a separate binary simulator on 24 full-tape inputs at each of 3,443 source addresses.

## How to reproduce 196 → 195 → 194

1. Extract `NF_AxCount_194_Verification.zip`. It contains the public 196-state table, its register program, and the repacked 196-state starting layout. The first three axiom row families stay in order. The next seven move. The script compares every instruction in each relocated row.
2. In the repacked layout, redirect five transitions. The state `e:5` becomes unreachable. Two additional changes make `d:129` unreachable. The verification package gives their original and new tape actions and state names in `reference/redirects.json`. Running `python3 verify.py` reconstructs the final graph and compares it with the Lean transition table.
3. The deck under `data194` contains executable search inputs for the 194-state result. Each scenario specifies two endpoint configurations and the tape region the search may read. The arrays use the state order in `alternate.in.labels.json`. `notes/084.min` and `notes/trimmed194.txt` are the historical minimizer records. Their integer row numbers use their respective parent tables, so use the symbolic redirects to reproduce the changes across layouts.
4. The fresh proof replay checked all 88 new Lean modules against the earlier compiled dependencies. The package contains all 1,785 source files for a rebuild from source and gives the Python, C++ and Lean commands. The full-tape replay took 50,541,177 literal steps. The proof attaches the unbounded simulation to the blank tape at step 57,607.

## Where the next state might come from

| Experiment | Observation | How to continue |
|---|---|---|
| Single state replacements in the 194-state table | A search found 32 tables of size 193 with exactly one failing phase scenario. Thirty missed the selector handoff at program counter 8 (increment register 0). Two missed the backward jump at program counter 9. All 32 failed the independent full-tape test. | Recompile the small refill routine at program counters 0–9, or search coordinated decoder edits. A one-phase discrepancy is sufficient to change the register program. |
| Repairs of those candidates and related near misses | An additional single-transition repair search tried 30,397,446 actions across 4,980 candidates without a table satisfying all scenarios. | Try two coordinated transitions, a different donor layout or a different refill implementation. |
| Alternative refill layouts | There are 48 physically distinct 194-state tables in an initial family that passed the phase checks. | Apply neutral walks to these independently. Check the initial register convention before trying to reuse the 194-state Lean theorem. |
| A different command dispatcher | Four 194-state candidates assign separate input tags to stack removal, swap, modus ponens and axiom generation. | Establish command completeness for that tag mapping before accepting a smaller table derived from it. |
| Axiom encodings | Candidate changes include folding two tester rows into one conditional or replacing one application-congruence row with a shorter law plus a strengthened K row. | Prove both directions against the original ten-row calculus and then price the literal binary table. |

## What counts as a result

A small graph is a search candidate. For the 194-state result, the two checked claims are distinct. First, the literal binary machine simulates the register program for unbounded time after its blank-tape startup. Second, the register machine is sound and has a proof word for every derivable conclusion. The attached Lean formalization proves both. The proof does not assert that the machine halts, that NF + AxCount is consistent, or that 194 states is minimal.

The public starting release is [NF + AxCount in 196 working states](https://github.com/wlad-svennik/notes/releases/tag/counting196).
