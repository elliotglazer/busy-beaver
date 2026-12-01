#!/usr/bin/env bash
# Run from the built upstream ZF191 directory with the Lean 4.35.0 tools on PATH.
set -euo pipefail
scratch=$(mktemp -d)
checker_dir=$(cd "$(dirname "$0")" && pwd)
roots=(PalomarZF191.Exact191Claim PalomarZF191.machine BinaryTape.Halts BinaryTape.zc PalomarZF192Theory.Consistent)
for module in Challenge Solution; do
  lake env leanexport "ZF191.$module" -- "${roots[@]}" > "$scratch/$module.ndjson"
done
python3 "$checker_dir/compare-exports.py" "$scratch/Challenge.ndjson" "$scratch/Solution.ndjson"
config="$scratch/nanoda.json"
cat > "$config" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
lake env leanexport ZF191.Solution -- PalomarZF191.exact191Claim PalomarZF191.nonhalting_of_consistent |
  nanoda_bin "$config" | tee "$scratch/nanoda.log"
grep -Fq 'Checked 25462 declarations with no errors' "$scratch/nanoda.log"
