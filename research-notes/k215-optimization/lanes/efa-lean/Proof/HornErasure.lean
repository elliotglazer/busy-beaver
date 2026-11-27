module
public import Champion.EFA303.Meaning

/-!
Erasure of the exact EFA303 calculus's zero, dummy and terminal bridge lines.
Source: contamination-erasure-source-proof.txt. No machine simulation is used.
-/

@[expose] public section
namespace EFA303.Proof.HornErasure
open Calculus

/-- The exact retained axioms and MP, without zero, dummy or the bridge. -/
inductive Bare : Nat → Type where
  | axiom (a b c : Nat) {f : Nat} : f ∈ axioms a b c → Bare f
  | mp {a b : Nat} : Bare a → Bare (imp a b) → Bare b

/-- Syntactic Horn spines have equality antecedents and an equality conclusion. -/
inductive Spine where
  | equal (a b : Nat)
  | arrow (a b : Nat) (tail : Spine)

def Spine.encode : Spine → Nat
  | .equal a b => eqCode a b
  | .arrow a b tail => imp (eqCode a b) tail.encode

def IsHorn (f : Nat) : Prop := ∃ s : Spine, s.encode = f

def goal : Nat := eqCode 0 (comp 1 0)
def bridge : Nat := imp goal 1

theorem goal_eq : goal = 59 := by rfl

theorem imp_injective {a b c d : Nat} (h : imp a b = imp c d) :
    a = c ∧ b = d := by
  have hp : M6.Source.Cantor.pair a b = M6.Source.Cantor.pair c d := by
    unfold imp at h
    omega
  exact M6.Source.Cantor.pair_injective hp

theorem imp_zero {a b : Nat} (h : imp a b = 0) : a = 0 ∧ b = 0 := by
  exact (M6.Source.Cantor.implication_zero_iff a b).mp h

theorem imp_ne_one (a b : Nat) : imp a b ≠ 1 := by
  intro h
  unfold imp at h
  omega

theorem imp_ne_two (a b : Nat) : imp a b ≠ 2 := by
  intro h
  unfold imp at h
  omega

theorem imp_ne_equal (a b c d : Nat) : imp a b ≠ eqCode c d := by
  intro h
  unfold imp eqCode at h
  omega

theorem equal_ge_three (a b : Nat) : 3 ≤ eqCode a b := by
  unfold eqCode
  omega

theorem horn_equal (a b : Nat) : IsHorn (eqCode a b) :=
  ⟨.equal a b, rfl⟩

theorem horn_arrow (a b : Nat) {f : Nat} (h : IsHorn f) :
    IsHorn (imp (eqCode a b) f) := by
  rcases h with ⟨s, rfl⟩
  exact ⟨.arrow a b s, rfl⟩

theorem not_horn_one : ¬ IsHorn 1 := by
  rintro ⟨s, hs⟩
  cases s with
  | equal a b =>
      change eqCode a b = 1 at hs
      have hg := equal_ge_three a b
      omega
  | arrow a b tail =>
      exact imp_ne_one (eqCode a b) tail.encode hs

theorem not_horn_bridge : ¬ IsHorn bridge := by
  rintro ⟨s, hs⟩
  cases s with
  | equal a b =>
      exact imp_ne_equal goal 1 a b hs.symm
  | arrow a b tail =>
      have hi := imp_injective hs
      exact not_horn_one ⟨tail, hi.2⟩

/-- Inverting a reachable Horn major forces an equality minor. -/
theorem horn_mp {a b : Nat} (h : IsHorn (imp a b)) :
    (∃ u v : Nat, a = eqCode u v) ∧ IsHorn b := by
  rcases h with ⟨s, hs⟩
  cases s with
  | equal u v =>
      exact False.elim (imp_ne_equal a b u v hs.symm)
  | arrow u v tail =>
      have hi := imp_injective hs
      exact ⟨⟨u, v, hi.1.symm⟩, ⟨tail, hi.2⟩⟩

theorem axiom_horn (a b c : Nat) {f : Nat} (h : f ∈ axioms a b c) :
    IsHorn f := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst f
  all_goals
    repeat
      first
      | exact horn_equal _ _
      | apply horn_arrow

/-- The five disjoint classes of conclusions, retaining bare proof witnesses. -/
def Classified (f : Nat) : Prop :=
  f = 0 ∨ f = 2 ∨ (IsHorn f ∧ Nonempty (Bare f)) ∨
    f = bridge ∨ (f = 1 ∧ Nonempty (Bare goal))

theorem classified_equal {a b : Nat} (h : Classified (eqCode a b)) :
    Nonempty (Bare (eqCode a b)) := by
  have hg := equal_ge_three a b
  rcases h with h0 | h2 | hh | hbr | h1
  · omega
  · omega
  · exact hh.2
  · exact False.elim (imp_ne_equal goal 1 a b hbr.symm)
  · omega

theorem classified_mp {a b : Nat} (ha : Classified a)
    (hm : Classified (imp a b)) : Classified b := by
  rcases hm with h0 | h2 | hh | hbr | h1
  · obtain ⟨rfl, rfl⟩ := imp_zero h0
    exact Or.inl rfl
  · exact False.elim (imp_ne_two a b h2)
  · obtain ⟨⟨u, v, hav⟩, htail⟩ := horn_mp hh.1
    subst a
    obtain ⟨da⟩ := classified_equal ha
    obtain ⟨dm⟩ := hh.2
    exact Or.inr (Or.inr (Or.inl ⟨htail, ⟨Bare.mp da dm⟩⟩))
  · obtain ⟨rfl, rfl⟩ := imp_injective hbr
    have hg : Nonempty (Bare goal) := classified_equal ha
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hg⟩)))
  · exact False.elim (imp_ne_one a b h1.1)

theorem classify {f : Nat} (d : Calculus.Derivation f) : Classified f := by
  induction d with
  | zero => exact Or.inl rfl
  | dummy => exact Or.inr (Or.inl rfl)
  | @«axiom» a b c f h =>
      exact Or.inr (Or.inr (Or.inl ⟨axiom_horn a b c h, ⟨Bare.axiom a b c h⟩⟩))
  | bridge => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | @mp a b da dm iha ihm => exact classified_mp iha ihm

def Bare.toFull {f : Nat} : Bare f → Calculus.Derivation f
  | .«axiom» a b c h => Calculus.Derivation.axiom a b c h
  | .mp da dm => Calculus.Derivation.mp (Bare.toFull da) (Bare.toFull dm)

/-- The extra formula constructors leave all equality consequences unchanged. -/
theorem equality_conservative (a b : Nat) :
    Nonempty (Calculus.Derivation (eqCode a b)) ↔ Nonempty (Bare (eqCode a b)) := by
  constructor
  · rintro ⟨d⟩
    exact classified_equal (classify d)
  · rintro ⟨d⟩
    exact ⟨d.toFull⟩

/-- The literal target1 is derivable exactly when the bare calculus proves59. -/
theorem full_target_iff_bare :
    Nonempty (Calculus.Derivation 1) ↔ Nonempty (Bare 59) := by
  constructor
  · rintro ⟨d⟩
    have hd := classify d
    rcases hd with h0 | h2 | hh | hbr | h1
    · omega
    · omega
    · exact False.elim (not_horn_one hh.1)
    · exact False.elim (imp_ne_one goal 1 hbr.symm)
    · simpa only [goal_eq] using h1.2
  · rintro ⟨d⟩
    have dg : Bare goal := by simpa only [goal_eq] using d
    exact ⟨Calculus.Derivation.mp dg.toFull Calculus.Derivation.bridge⟩

end EFA303.Proof.HornErasure
