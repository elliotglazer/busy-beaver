module
public import Q218.Frame64Sample

@[expose] public section
namespace Q218.Frame64SampleCoverage
open M6.Source M6.Runtime Q218.CheckCoverage64

theorem targetCheck_of_local (fuel : Nat) (i : Index) (next : Option Nat)
    (k : Index) (extra : Nat) (e : Eff) (br : Branch)
    (hk : k.val = next.getD 0) (hs : (Q218.Program.path k).length <= 38)
    (hc : Q218.RuntimeContracts.check fuel
      ⟨br, Q218.CheckCoverage64.rootFrame (Q218.Program.path i),
        Q218.CheckCoverage64.rootFrame (Q218.Program.path k) extra e⟩ = true) :
    targetCheck fuel i next extra e br = true := by
  have hb : next.getD 0 < 4702 := by rw [← hk]; exact k.isLt
  have he : (⟨next.getD 0, hb⟩ : Index) = k := Fin.ext hk.symm
  simp only [targetCheck, dite_eq_left hb]
  rw [he]
  exact Bool.and_eq_true_iff.mpr ⟨by simp only [hs, decide_true], hc⟩

theorem target28 : targetCheck 600 28 (some 29) 0 (.inc 1) none = true := by
  apply targetCheck_of_local 600 28 (some 29) 29 0 (.inc 1) none rfl
  · rw [Q218.Frame64Sample.path29_exact]
    decide
  · rw [Q218.Frame64Sample.path28_exact, Q218.Frame64Sample.path29_exact]
    exact Q218.Frame64Sample.inc28_checked

theorem target541_zero :
    targetCheck 600 541 (some 544) 0 .none (some (8, true)) = true := by
  apply targetCheck_of_local 600 541 (some 544) 544 0 .none (some (8, true)) rfl
  · rw [Q218.Frame64Sample.path544_exact]
    decide
  · rw [Q218.Frame64Sample.path541_exact, Q218.Frame64Sample.path544_exact]
    exact Q218.Frame64Sample.dec541_zero_checked

theorem target541_positive :
    targetCheck 600 541 (some 542) 1 (.dec 8) (some (8, false)) = true := by
  apply targetCheck_of_local 600 541 (some 542) 542 1 (.dec 8) (some (8, false)) rfl
  · rw [Q218.Frame64Sample.path542_exact]
    decide
  · rw [Q218.Frame64Sample.path541_exact, Q218.Frame64Sample.path542_exact]
    exact Q218.Frame64Sample.dec541_positive_checked

theorem target542 : targetCheck 600 542 (some 543) 0 (.inc 2) none = true := by
  apply targetCheck_of_local 600 542 (some 543) 543 0 (.inc 2) none rfl
  · rw [Q218.Frame64Sample.path543_exact]
    decide
  · rw [Q218.Frame64Sample.path542_exact, Q218.Frame64Sample.path543_exact]
    exact Q218.Frame64Sample.inc542_checked

theorem instruction28 : checkInstruction 600 28 (.inc 8 (some 29)) = true := target28

theorem instruction541 :
    checkInstruction 600 541 (.dec 6 (some 544) (some 542)) = true := by
  change (targetCheck 600 541 (some 544) 0 .none (some (8, true)) &&
    targetCheck 600 541 (some 542) 1 (.dec 8) (some (8, false))) = true
  rw [target541_zero, target541_positive]
  rfl

theorem instruction542 : checkInstruction 600 542 (.inc 1 (some 543)) = true := target542

theorem code28 : codeAt 28 = some (.inc 8 (some 29)) := by
  rw [codeAt, ← Q218.Program.resolve_tree]
  exact Q218.Program.resolved28

theorem code541 : codeAt 541 = some (.dec 6 (some 544) (some 542)) := by
  unfold codeAt
  decide +kernel

theorem code542 : codeAt 542 = some (.inc 1 (some 543)) := by
  unfold codeAt
  decide +kernel

theorem checked28 : checkAt 600 28 = true := by
  simp only [checkAt, code28, Option.any_some]
  exact instruction28

theorem checked541 : checkAt 600 541 = true := by
  simp only [checkAt, code541, Option.any_some]
  exact instruction541

theorem checked542 : checkAt 600 542 = true := by
  simp only [checkAt, code542, Option.any_some]
  exact instruction542

theorem covered28 : ∃ code, resolveAt Q218.Program.sites 28 = some code ∧ Implements 28 code :=
  checked_at 600 28 checked28

theorem covered541 : ∃ code, resolveAt Q218.Program.sites 541 = some code ∧ Implements 541 code :=
  checked_at 600 541 checked541

theorem covered542 : ∃ code, resolveAt Q218.Program.sites 542 = some code ∧ Implements 542 code :=
  checked_at 600 542 checked542

end Q218.Frame64SampleCoverage
