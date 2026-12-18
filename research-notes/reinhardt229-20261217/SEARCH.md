# How the nine decoder folds were found

The three-command input had 238 working states with its shortened launch. The search held its ordered register instructions fixed and varied the parentheses in its binary emitter grammar. Rebracketing preserved all 4,823 instructions, including destinations, both before and after inlining clears. The selected tree has depth 32. With the original launch and the direct increment arm at state 85, its decoder has 240 graph-reachable states.

## Search

CaDiCaL 1.9.5, through the `Cadical195` interface of `python-sat` 1.9.dev27 on Python 3.12.14, selected compatible pairs of grammar intervals, their parent sides and the splits needed for routing. Crossing intervals and inconsistent splits were excluded. A dynamic program filled the remaining parentheses subject to the decoder's left-branch bound. A second SAT selection on the resulting physical table found nine mutually compatible folds. The first stage requested eight pairs. The physical table also admitted a ninth.

For provenance, the search command in the development tree was

```sh
python -B -u dense.py ../anneal/F238 F238- --mode bypass85 --threshold 8 --rounds 250 --maxspan 17
```

The release checks use the selected layout directly. The development search and its dependencies are unnecessary for replay.

## Local rule

A fold `[a,b,[h0,h1]]` uses state numbers before folding. Every incoming transition to a writes zero and moves left. Every incoming transition to b writes one and moves left. The cell on the right therefore distinguishes the two cases.

On read bit d, a null entry keeps the common transition. Otherwise the shared state writes d and moves right to the indicated router. On the side bit s the router writes s and moves left to a child whose transition on d equals the old transition of a when s is zero and of b when s is one. This adds two steps while preserving the tape, head location and successor of the original transition up to state renumbering. The nine folds have disjoint endpoints. Their routers and router children remain outside every folded pair.

The folds leave 231 states. Replacing the three-state launch by one state leaves 229. The guard first checked at step 16 in the old launch is present at step 19 in the new launch, translated five cells left.

## Independent check

From the directory containing the layout and table, run

```sh
python -B check_folds.py PATH-TO/reinhardt-287-336-milestones
cadical -q folds.cnf
```

The Python check uses only the standard library. It reconstructs the 240-state table from the pinned no-DC source, enumerates 19 legal fold options and 51 pairwise conflicts, validates the recorded selection against every clause, and regenerates the shortened table. The optional `--emit-cnf NEWFILE` writes a fresh copy of the SAT instance.

The 190-variable, 339-clause instance asks for at least nine compatible options on this fixed table. The first 19 variables encode the options in the comment lines. The remaining variables encode prefix counts. CaDiCaL 2.1.2 returned SAT with exit code 10 and selected options 1, 3, 5, 6, 8, 9, 10, 18 and 19, exactly the recorded selection. This check establishes feasibility for these folds. It makes no minimality claim or claim about the unbounded mathematical argument.

