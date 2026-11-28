# Full NF with 173 states and a shorter blank startup

The binary machine in [machine/candidate.tm](machine/candidate.tm) has 173 working states and a separate halt. Six physical transition substitutions shorten blank startup from 67,998 to 67,884 steps. Across the 3,932 symbolic phase domains they reduce literal steps from 1,901,311 to 1,898,063. Both tables use the same 20 pumps and perform 92,690 pump applications.

The [source](machine/source.sites.json) changes 70 instruction addresses relative to the vendored NF173 release. The replay checks all 2,976 opcodes and arguments in order and recomputes every source successor and wraparound. This preserves the original NF program, including its extensionality row. The calibration is inherited from that program. The phase checker establishes the physical simulation and exact blank startup. The resulting machine SHA-256 is `2c29bb02f6707efde9a706c512c044e79a77ebfcdac151d3907a12f09d44857b`.

## Reproduce

Run `python -B replay.py` in this directory using Python 3.10 or newer. The program compares the source with the repository's vendored NF173 archive, reconstructs the six substitutions from the address-recompiled table and checks all symbolic traces against the literal machine. It writes temporary checker outputs in a scratch directory. The [receipt](replay-receipt.json) records all 346 working rows used by the warm phases and 235 rows used during blank startup.

Run `python -B rerun_search.py` to repeat the finite searches with Python and Node.js. The first explores every incoming-row substitution combination for 12 possible deletions from 298 radius-five alternatives. Each of the 672 assignments fails at least one concrete phase. A second search derives alternatives from sample tape contexts within ten cells of the head and tests 1,694,272 assignments over 14 possible deletions. Each has a counterexample. Counts include assignments that can describe the same machine for different requested deletions. These finite searches do not establish a global lower bound on the state count.

The six accepted substitutions are recorded in [macro-options.json](search/macro-options.json). Each skips a short segment with the same net head move and tape effect. The two larger searches also permit pairs of bounded execution paths to reach a common machine configuration. Individual substitutions can interfere when combined. The concrete and symbolic replays test the resulting table.
