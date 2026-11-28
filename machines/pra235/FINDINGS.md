# PRA235 from two decoder rotations

The bounded search began with the frozen PRA236 source paths (SHA-256 `e88efba83fd675e7e62a1b135029f0b5b96764721a11322c2ebd167d7b85dea8`) and native delta (`d78b3d1114fab8f3dfdbb90a7fbe2475d206e24e4bb5c1e81c7e8977b78325d2`) applied to the PRA241 sparse table (`f6322f0aa4ca6f86cbcec7f18c6fbb661fd90b7c72d3ace894361f558b2f89e0`). The source grammar, ordinary proof predicate, and input domains are frozen.

The first rotation could reuse a matching live branch state. When the displaced child had just one incoming transition and avoided the protected unary-engine controls, it could also be reused in place as the new branch. We kept quotient size exactly 236 after the first rotation and selected strict decreases after the second. Sparse labels below 84 and the named protected controls were excluded as rotation roots. Graph reachability is rooted at native 74. Duplicate native tables were deduplicated by their literal changed rows. This defines the search scope.

Of 111 first-step proposals, 106 distinct neutral tables passed the quotient filter. Allowing shared states and recycling on the second step gave 11,762 scored pairs. Of the 211 distinct tables with a smaller quotient, 175 passed the combined address/ordinal-CFG check. Three met the former exact startup time but failed the zero branch at ordinal 969. The remaining 172 did not meet that old time. Separate body-only tests left two sparse tables that met every one of the 5,117 concrete source representatives. Both have the exact same address file and dense table. The one-rotation shortcut through state 92 alone failed the zero branch at ordinal 3,835, so the neutral preparatory rotation mattered.

A revised bounded blank search checked up to one million steps from each sparse candidate control, a head radius of 5,000, and 128 tested source boundaries. The real start 74 reaches precisely the original complete register frame at time 128,812, 108 ticks later than the frozen predecessor. Checking only time 128,704 had discarded both viable layouts. The discrepancy is in the initial finite computation and leaves the primitive-recursive history transformations intact.

The independent interval resolver compares all 5,116 source edges and all 3,954 ordered opcode/operand pairs. Only 95 address words differ from PRA236. The full arbitrary-padding, arbitrary-file symbolic check covers all 5,117 cases with D=86 and a maximum of 542 symbolic ticks. The separate literal replay compares both tables on every blank step and verifies the complete transition square for 238 reachable native working labels and 235 dense ones.

The final table SHA-256 is `1fe712d15d70f49bf078e287975408f1b7feb65e75ba33e97cec60ab13534b31`. The symbolic transcript is `f14f7bcb4a1374fe9422ff53d02ce3623660f262e1319cc5dec5294632b245e6`. The paper states the actual new flat-history bound. These results give no lower bound.

## Reproduction

In the author search directory, run `node screen.cjs`, `node bootstrap-survivors.cjs`, `python -B certify235.py`, and `python -B binding235.py`. The first two are the bounded optimizer and physical screen. The last two establish the final symbolic and literal finite applications. The portable proof packet also contains these research files at their original relative depth together with the required ancestral inputs.
