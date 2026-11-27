Shared Lean build preparation

{
  "shared_source_checkout": "lanes/bb196-lean-build/pa196",
  "upstream_pin": "407cdc356f6b586635e71ac92be394255f4bfea4",
  "lean": "leanprover/lean4:v4.35.0",
  "mathlib_pin": "56a005855ea17e0b0958f73ec801ae140b0a1679",
  "remote_reference_workspace": "C:/K215Proof/BB196/pa196",
  "remote_reference_status": "Previously verified; current availability not yet rechecked.",
  "shared_build_owner": "root"
}

Use the one pinned dependency checkout and compiled cache. Do not copy or rebuild Foundation/Mathlib separately for each champion. New project modules belong to separate K214/PRA243/EFA303 namespaces and output directories, outside the pinned upstream source tree. Heavy builds run on authorized AWS capacity, under the existing process/memory/disk bounds. A source-only preparation record is not an approved Lean target. Exact final statements must be reviewed before freezing.
