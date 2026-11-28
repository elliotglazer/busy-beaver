# PA184 decoder and trace optimization, November 28, 2026

The smallest machine found in this search has **184 working states**. The attached ten-edit machine reaches the same blank-start configuration after 44,155 steps, 26 fewer than the release table. Across the 6,776 boundary cases it saves 1,208 transitions in total. The aggregate counts each test case once. It does not measure a full PA computation.

The new table is `historywitness-0.tm`, SHA-256 `3e87696082ec7b93bcc89867788eda26e01943ea40c5280019e1964e8e119f32`. Its JSON and map files record the sparse transition system and the projection to literal control numbers. The `bootSteps` field records the new startup length. The inherited `boot` field is the original checkpoint.

## Replay the table

From this directory, run the following commands with Node.js. They require only files in this repository.

```sh
node ../../machines/pa184/verify.cjs
node literal-cut.cjs historywitness-0
```

The second command checks each prescribed row against the literal table. It checks both transitions of all 29 protected register controls, every literal boundary case against its released final control, head and 47-bit tape window, and the entire blank-start tape against the released checkpoint. The final head is at −121 and the tape contains 186 ones. The released checker reconstructs 3,810 source edges. Matching their physical boundaries and preserving the register induction transfers the released ordinary PA halting equivalence to this table. The transfer reuses the published proof and its source encodings. This package adds a finite replay checker, not a new Lean formalization.

## Reproduce the ten-edit witness

The search writes intermediate JSON, map and machine files beside the scripts. Use a disposable checkout for a full run. Install the version of python-sat listed in `requirements.txt` into a Python environment with CaDiCaL support.

```sh
python -m pip install -r requirements.txt
node variants.cjs
node split.cjs
node bootcut.cjs
node histcut.cjs --history
python shortcut-bound.py
python conditional-183.py
node histcut.cjs --history --witness
python allocate.py historywitness
node literal-cut.cjs historywitness-0
```

The split search distinguishes controls by the read symbols observed after each incoming transition. The final refinement uses ten rounds. The shortcut search replaces a trajectory segment by one transition when the net displacement is one cell and every other changed cell recovers its initial symbol. It permits original segments up to 31 transitions. The SAT relaxation requires a row whenever an observed occurrence lies outside all selected skips that could cover it. It also preserves overlapping actions and destinations for merged controls. The original controls admit 19 shortcuts. The history-sensitive controls admit 28. Both grammars reject 183 states, including all combinations of their respective shortcuts. The attached 184-state witness realizes the latter bound.

## Other searches

`search-results.json` records the tested counts, allocation results and boundary failures. The 83 joint address and routing proposals gave 17 valid layouts and five distinct literal tables, all with 184 states. Among 6,942 proposals that embedded ordered macro tokens into larger donor address trees with gaps, 104 passed the local screen and all 104 failed the full verifier. The local screen requires unchanged return and jump targets after renaming. It can exclude proposals that reroute through equivalent jumps.

The reconvergence search enumerated replacements whose edited paths could rejoin an original path within eight transitions. Of 616 proposals, 170 passed the boundary and startup checks. The exact quotients for the resulting sparse programs had 184 states in 153 cases and 185 in 17 cases. The coordinated incoming-arm search tried 1,201 edits across 34 target controls. None passed. These results concern the address, trajectory and quotient grammars implemented here. A smaller ordinary PA machine remains open.

To reproduce the address searches after the baseline generation above, run `python allocate.py variant`, `node replay.cjs`, `node rotate.cjs`, `python allocate.py rotation`, then `node rotate.cjs` again. Run `node nested.cjs`, `node joint.cjs`, `python allocate.py joint`, and `node gapped.cjs` for their respective families. Passing the accepted numeric IDs to `node joint.cjs` replays the allocated literal tables. Run `node redirect.cjs` for the successor repairs and `node newstart.cjs` for alternative startups.

For paired trajectory edits use `node bootcut.cjs --pairs` and `node histcut.cjs --history --pairs`. Run `node twostep.cjs` and `node rejoin.cjs 0` for longer local substitutions. The allocator takes a generated filename family as its argument, for example `python allocate.py rejoin0` or `python allocate.py histpair`.
