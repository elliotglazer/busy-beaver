Latest runtime artifact: 380 states via native-bootstrap reuse. See bootstrap-reuse.txt and efa20-bootstrap380/artifact.json. The 427-state first feasibility artifact below is preserved unchanged.

EFA20 literal runtime candidate -- first feasibility artifact

427 working states, binary alphabet; dense start 0 and halt 427.
This is a runtime implementation of the frozen 20-schema EFA candidate.
The EFA arithmetic/calculus consistency comparison remains separate and open.
These are Python research checks, not a new Lean/Rocq kernel theorem.

Final files: efa20-literal/machine.native.tm, machine.tm, runtime.json,
initializer.json, artifact.json. All three receipts refer to the same exact wrapped startup and source/table.

Evidence:
- 8,735/8,735 symbolic primitive/branch cases, arbitrary natural gap and
  complete valid register file, maximum 596 symbolic steps, gap growth at most 1.
- Every protected native file-box row is unchanged.
- Exact blank start reaches a 64-cell frame with logical registers
  [2,0,0,0,0,0,0,0,0], at C0 source ordinal 0.
- Dense table is exactly the native table under the recorded state map.
- Source word preserves all 6,800 original C0 instructions and all targets,
  with three wraparound edges redirected through a single identity step.
- Added PA root0 prefix has 25 instructions and is unreachable after entry.

Source pipeline (run from workspace root, outputs must be fresh):
  python lanes/efa-runtime/reassociate.py
  python lanes/efa-runtime/reassociate_goal.py
  python lanes/efa-runtime/add_pa_prefix.py
  python lanes/integration/allocate_pa196.py --source lanes/efa-runtime/efa20-pa-prefix.sites.json --output lanes/efa-runtime/allocation-pa-prefix-v2 --engine lanes/physical-folds/pa196-normalized-runtime-rows.json --fresh 240 --limit 25
  python lanes/efa-runtime/repair_cc2.py
  python lanes/efa-runtime/build_initializer.py
  python lanes/efa-runtime/check_efa_candidate.py --source lanes/efa-runtime/efa20-pa-prefix.sites.json --table lanes/efa-runtime/efa20-literal/machine.native.tm --output lanes/efa-runtime/efa20-literal/runtime.json
  python lanes/efa-runtime/check_artifact.py

Why larger than the 307-node emitter:
- Balanced schema grouping reduces source depth 53 to 41 without adding DAG nodes.
- Goal 29's right-hand CI6 increments have no compatible PA native entry.
  Reassociation puts every CI6 on a left branch, raising the source to 325 nodes.
- Retaining the PA engine's shared zero-prefix and an identity loop wrapper
  gives 336 nodes, 6,826 instructions, depth47, maximum zero run6.
- Conservative physical allocation gives 369 states, including runtime helpers.
- The compact borrowed counter initializer plus explicit root1 entry adds 58.

Important failed experiments are retained, not promoted:
- Direct 307-node allocation conflicts at root84 with the inherited engine.
- Relaxing root84 gives 339 states but fails startup and CI6/read1 runtime.
- Writing a zero marker in that new increment entry also fails.
- Left-increment reassociation without preserving PA prefix gives 357 states
  but fails two continuations and startup.
- 48-cell padding is too short for several new long paths. 64-cell padding passes.
- Two CC2 entries ending 101 require old PA q108/1's (0,L,10) action,
  rather than the allocator's generic (0,L,16); every affected use is checked
  and the complete final symbolic replay passes.

Accepted K214 and all frozen/public sources remain unchanged.
