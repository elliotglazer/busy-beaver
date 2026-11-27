module
public import Champion.K214.Runtime.NativeTable
public import RootedRelabeling

/-! Finite dense/native K214 correspondence, followed by generic finite-run transport.
Every read row for dense controls0..214 is included, including both absent halt rows.
No K-calculus, set-theoretic assumption, or draft target is imported. -/

@[expose] public section
namespace K214.Runtime
open M6.Zip
open ChampionLean.RootedRelabeling

/-- There are214 working controls and the halting control in the finite map. -/
theorem native_labels_size : nativeLabels.size = 215 := by decide +kernel

/-- The finite control map has no repeated native label. -/
theorem native_labels_distinct : nativeLabels.toList.Nodup := by decide +kernel

theorem start_label : label 0 = 74 := by decide +kernel

theorem dispatcher_label : label 75 = 84 := by decide +kernel

theorem halt_label : label 214 = 254 := by decide +kernel

private theorem rows_check :
    (List.range 215).all (fun q => [false, true].all (fun b =>
      decide (nativeMachine (label q) b =
        (Literal.machine q b).map (mapAction label)))) = true := by
  decide +kernel

/-- Exact transition correspondence on all215 dense controls and both read bits. -/
theorem rows_conjugate (q : Nat) (hq : q < 215) (b : Bool) :
    nativeMachine (label q) b = (Literal.machine q b).map (mapAction label) := by
  have hqcheck := List.all_eq_true.mp rows_check q (List.mem_range.mpr hq)
  have hb : b ∈ [false, true] := by cases b <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp hqcheck b hb)

private theorem targets_check :
    (List.range 215).all (fun q => [false, true].all (fun b =>
      match Literal.machine q b with
      | none => true
      | some (_, _, t) => decide (t < 215))) = true := by
  decide +kernel

/-- Every defined dense transition remains in the finite domain of the map. -/
theorem targets_bounded (q : Nat) (b w d : Bool) (t : Nat) (hq : q < 215)
    (h : Literal.machine q b = some (w, d, t)) : t < 215 := by
  have hqcheck := List.all_eq_true.mp targets_check q (List.mem_range.mpr hq)
  have hb : b ∈ [false, true] := by cases b <;> simp
  have ht := List.all_eq_true.mp hqcheck b hb
  rw [h] at ht
  exact of_decide_eq_true ht

/-- The accepted dense blank configuration maps to the exact native start. -/
theorem blank_maps : mapConf label Literal.blank = nativeBlank := by
  change (⟨label 0, [], []⟩ : Conf) = ⟨74, [], []⟩
  rw [start_label]

/-- Exact finite-run transport identifies the two blank-tape halting predicates. -/
theorem blank_halts_iff_native :
    Halts Literal.machine Literal.blank ↔ Halts nativeMachine nativeBlank := by
  have h := halts_map_iff (D := Literal.machine) (N := nativeMachine)
    (label := label) (limit := 215) rows_conjugate targets_bounded
    Literal.blank (by decide +kernel)
  rw [blank_maps] at h
  exact h.symm

end K214.Runtime
