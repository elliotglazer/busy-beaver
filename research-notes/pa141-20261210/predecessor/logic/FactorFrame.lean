-- Adapted for the joint 147-state calculus, December 2026.
module

public import FactorCodes
public import Transfer

/-!
# Interpreting native proofs in arbitrary ordinary PA models

The carrier is the original arithmetic carrier. Membership is a first-order
relation in 0, S, +, ×, =. Every instance of the native selection property is
obtained using induction on a represented arithmetic predicate.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

def member {A : Arith} (i z : V A) :=
  ∃ L b w, z = pack L (pack b w) ∧ i < L ∧ Div (factor b i) w

abbrev frame (A : Arith) : Frame := ⟨V A,0,member⟩

variable {A : Arith}

theorem df_member : Def2 (member (A := A)) := by
  intro n x z hx hz
  unfold member
  apply DF.ex; apply DF.ex; apply DF.ex
  apply DF.and (hz.up.up.up.eq (DT.top.up.up.pack (DT.top.up.pack .top)))
  exact (hx.up.up.up.lt DT.top.up.up).and ((DT.top.up.factor hx.up.up.up).div .top)

theorem df_sat (φ : FOFormula) {n : Nat} (ρ : Nat → Slots A n → V A)
    (hρ : ∀ i, DT (ρ i)) : DF (fun e => (frame A).sat (fun i => ρ i e) φ) := by
  induction φ generalizing n with
  | bot => exact DF.bot
  | eq i j => exact (hρ i).eq (hρ j)
  | mem i j => exact df_member (hρ i) (hρ j)
  | imp φ ψ ih ik => exact (ih ρ hρ).imp (ik ρ hρ)
  | all x φ ih =>
    let σ (i : Nat) : Slots A (n+1) → V A :=
      if i = x then fun e => e.last else fun e => ρ i e.trim
    have hs : ∀ i, DT (σ i) := by
      intro i; unfold σ; split
      · exact .top
      exact (hρ i).up
    have he (e : Slots A (n+1)) :
        (fun i => σ i e) = upd (fun i => ρ i e.trim) x e.last := by
      funext i; by_cases h : i = x <;> simp [σ,upd,h]
    change DF (fun e => ∀ a : V A, (frame A).sat (upd (fun i => ρ i e) x a) φ)
    apply DF.all
    exact (ih σ hs).congr (fun e => by rw [he])

theorem df_instance (φ : FOFormula) (x : Nat) (ρ : Nat → V A) :
    Def1 (fun t => (frame A).sat (upd ρ x t) φ) := by
  intro n t ht
  let σ (i : Nat) : Slots A n → V A := if i = x then t else fun _ => ρ i
  have hs : ∀ i, DT (σ i) := by
    intro i; unfold σ; split
    · exact ht
    exact .const _
  have he (e : Slots A n) : (fun i => σ i e) = upd ρ x (t e) := by
    funext i; by_cases h : i = x <;> simp [σ,upd,h]
  exact (df_sat φ σ hs).congr (fun e => by rw [he])

section
variable [m : Laws A]
include m

theorem member_lt {i z : V A} (h : member i z) : i < z := by
  obtain ⟨L,b,w,rfl,hi,_⟩ := h
  exact lt_of_lt_of_le hi (pack_ge _ _)

theorem member_code (i L b w : V A) :
    member i (pack L (pack b w)) ↔ i < L ∧ Div (factor b i) w := by
  refine ⟨?_,fun h => ⟨L,b,w,rfl,h⟩⟩
  rintro ⟨L',b',w',e,h⟩
  obtain ⟨rfl,f⟩ := pack_inj e
  obtain ⟨rfl,rfl⟩ := pack_inj f
  exact h

theorem represent (L : V A) {P : V A → Prop} (hp : Def1 P) :
    ∃ z, ∀ i, member i z ↔ i < L ∧ P i := by
  obtain ⟨b,w,hw⟩ := bounded_code L hp
  exact ⟨pack L (pack b w),fun i =>
    (member_code i L b w).trans (and_congr_right (hw i))⟩

theorem selector : Native.Selects (frame A) where
  irr := fun u h => lt_irr u (member_lt h)
  select := by
    intro u v i φ ρ
    change V A at u v
    let P (t : V A) := (member t u ∨ t = v) ∧ (frame A).sat (upd ρ i t) φ
    have hp : Def1 P := by
      intro n x hx
      exact ((df_member hx (.const u)).or (hx.eq (.const v))).and (df_instance φ i ρ hx)
    obtain ⟨z,hz⟩ := represent (S (u+v)) hp
    refine ⟨z,fun t => (hz t).trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩⟩
    rcases h.1 with h|h
    · exact lt_of_le_of_lt (le_trans (lt_le (member_lt h)) (le_add u v)) (lt_succ _)
    · subst t; rw [plus_comm]; exact lt_of_le_of_lt (le_add _ _) (lt_succ _)

end

theorem native_valid (h : Peano A) {c : Nat} (d : CGB2Proof c) (ρ : Nat → V A) :
    (frame A).sat ρ (Native.read c) := by
  letI : Laws A := ⟨h⟩
  exact Native.sound selector d ρ

theorem native_consistency (h : Peano A) : ¬CGB2Inconsistent := by
  letI : Laws A := ⟨h⟩
  exact Native.consistent (selector (A := A))

#print axioms df_instance
#print axioms selector
#print axioms native_valid
#print axioms native_consistency
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
