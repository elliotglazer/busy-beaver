module
public import Q218.CheckCoverage64

/-!
Join already proved contiguous coverage intervals for the exact Q218 program.
The hypotheses are the actual chunk exports, including source resolution and
all-input implementation. These lemmas perform no new instruction checks and
do not assert that any unchecked interval is covered.
-/

public section
namespace Q218.Coverage64
open M6.Source Q218.CheckCoverage64

/-- Join two intervals sharing their excluded/included boundary. -/
theorem coverage_join {lo mid hi : Nat}
    (left : ∀ (i : Index), lo ≤ i.val → i.val < mid →
      ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code)
    (right : ∀ (i : Index), mid ≤ i.val → i.val < hi →
      ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code) :
    ∀ (i : Index), lo ≤ i.val → i.val < hi →
      ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code := by
  intro i hlo hhi
  by_cases hmid : i.val < mid
  · exact left i hlo hmid
  · exact right i (Nat.le_of_not_lt hmid) hhi

/-- A joined proof for the exact valid-index interval yields full coverage. -/
theorem coverage_of_full_range
    (covered : ∀ (i : Index), 0 ≤ i.val → i.val < 4702 →
      ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code) :
    Coverage := by
  intro i
  exact covered i (Nat.zero_le i.val) i.isLt

end Q218.Coverage64
