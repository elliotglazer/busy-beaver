module

public import PAModel

/-! A model of the three ordinary set-theory schemes. Separation is available for
    first-order definable predicates with parameters, with no full powerset assumption. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp
open FOFormula

structure Space extends Frame where
  draw : Nat → U
  rich : ∀ a : U, ∀ B : Nat, ∃ i ≥ B, draw i = a
  empty : ∃ e : U, ∀ u, ¬mem u e
  adjoin : ∀ a b : U, ∃ z, ∀ u, mem u z ↔ mem u a ∨ u = b
  separate : ∀ (a : U) (i : Nat) (φ : FOFormula) (ρ : Nat → U),
    ∃ z, ∀ u, mem u z ↔ mem u a ∧ toFrame.sat (upd ρ i u) φ

abbrev SetFrame := frame One.SetAx
abbrev SetCons := Cons One.SetAx []

theorem has_empty (hc : SetCons) : ∃ e : SetFrame.U, ∀ u, ¬SetFrame.mem u e := by
  have h := valid hc (name _) (Two.emptyCol 0 1) (.ax (.empty (by decide)))
  rw [Two.emptyCol, Frame.sat_ex] at h
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun u => ?_⟩
  rw [Frame.sat] at he
  have h := he u
  rw [Frame.sat_neg, Frame.sat, upd_self, upd_ne (show 1 ≠ 0 by decide), upd_self] at h
  exact h

theorem has_adjoin (hc : SetCons) (a b : SetFrame.U) :
    ∃ z, ∀ u, SetFrame.mem u z ↔ SetFrame.mem u a ∨ u = b := by
  let ρ := upd (upd (name One.SetAx) 1 b) 2 a
  have h := valid hc ρ (Two.adjCol 0 1 2 3)
    (.ax (.adj (by decide) (by decide) (by decide) (by decide) (by decide)))
  rw [Two.adjCol, Frame.sat_ex] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z,fun u => ?_⟩
  rw [Frame.sat] at hz
  have h := hz u
  rw [Frame.sat_iff, Frame.sat_or, Frame.sat, Frame.sat, Frame.sat] at h
  simpa [ρ,upd] using h

theorem has_separate (hc : SetCons) (a : SetFrame.U) (i : Nat) (φ : FOFormula)
    (ρ : Nat → SetFrame.U) :
    ∃ z, ∀ u, SetFrame.mem u z ↔ SetFrame.mem u a ∧ SetFrame.sat (upd ρ i u) φ := by
  let y := i + φ.freshVar + 1
  let k := y+1
  have hiy : i ≠ y := by unfold y; omega
  have hik : i ≠ k := by unfold k y; omega
  have hky : k ≠ y := by unfold k; omega
  have hf : φ.hasFree k = false :=
    hasFree_eq_false_of_usesVar (usesVar_of_ge_freshVar _ (by unfold k y; omega))
  have h := valid hc (upd ρ y a) (Two.sepCol i y k φ) (.ax (.sep hiy hik hky hf))
  rw [Two.sepCol, Frame.sat_ex] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z,fun u => ?_⟩
  rw [Frame.sat] at hz
  have hh := hz u
  rw [Frame.sat_iff, Frame.sat_and, Frame.sat, Frame.sat, upd_self, upd_ne hik.symm,
    upd_self, upd_ne hiy.symm, upd_ne hky.symm, upd_self] at hh
  refine hh.trans (and_congr_right (fun _ => SetFrame.sat_agree φ ?_))
  intro t ht; by_cases e : t = i
  · subst t; rw [upd_self, upd_self]
  have hty : t ≠ y := by unfold y; omega
  have htk : t ≠ k := by unfold k y; omega
  rw [upd_ne e, upd_ne htk, upd_ne hty, upd_ne e]

def universeOf (hc : SetCons) : Space where
  toFrame := SetFrame
  draw := name _
  rich := name_large hc
  empty := has_empty hc
  adjoin := has_adjoin hc
  separate := has_separate hc

theorem model_of_cons (hc : ¬ ND One.SetAx [] .bot) : Nonempty Space :=
  ⟨universeOf hc⟩

#print axioms model_of_cons
end ConjectureMachines.Zf173.Logic.PAInterp
