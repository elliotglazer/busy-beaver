module
public import Champion.EFA303.Proof.SumCongruence

/-!
The literal-equality quotient of the exact raw-code function algebra.
Source: raw-decoder-source-proof.txt:65-116 and the literal-congruence step
of efa-conventional-calibration.txt:36-43. This intermediate quotient is
neither the Boolean algebra nor the later arithmetic U(delta) quotient.
-/

@[expose] public section
namespace EFA303.Proof.LiteralQuotient
open Calculus
open HornErasure (Bare)

/-- Literal equality means existence of an actual retained-calculus proof. -/
def related (a b : Nat) : Prop := Nonempty (Bare (eqCode a b))

theorem related_refl (a : Nat) : related a a := ⟨BareIdentity.refl a⟩

theorem related_symm {a b : Nat} (h : related a b) : related b a := by
  obtain ⟨d⟩ := h
  exact ⟨BareIdentity.symm d⟩

theorem related_trans {a b c : Nat} (ha : related a b) (hb : related b c) :
    related a c := by
  obtain ⟨da⟩ := ha
  obtain ⟨db⟩ := hb
  exact ⟨IdentityAdapters.trans da db⟩

/-- Both composition arguments respect literal proof equality. -/
theorem related_comp {a a' b b' : Nat} (ha : related a a') (hb : related b b') :
    related (comp a b) (comp a' b') := by
  obtain ⟨da⟩ := ha
  obtain ⟨db⟩ := hb
  exact ⟨IdentityAdapters.trans (IdentityAdapters.compLeft da b)
    (IdentityAdapters.compRight a' db)⟩

/-- Both pairing arguments respect literal proof equality. -/
theorem related_pair {a a' b b' : Nat} (ha : related a a') (hb : related b b') :
    related (pairCode a b) (pairCode a' b') := by
  obtain ⟨da⟩ := ha
  obtain ⟨db⟩ := hb
  exact ⟨IdentityAdapters.pairCong da db⟩

/-- SUM descends by consuming the proved witness-based congruence operation. -/
theorem related_sum {a a' b b' : Nat} (ha : related a a') (hb : related b b') :
    related (sumCode a b) (sumCode a' b') := by
  obtain ⟨da⟩ := ha
  obtain ⟨db⟩ := hb
  exact ⟨SumCongruence.sumCongruence da db⟩

/-- The equivalence structure is proved entirely from retained proof constructors. -/
def literalSetoid : Setoid Nat where
  r := related
  iseqv := ⟨related_refl, related_symm, related_trans⟩

/-- Raw function codes modulo provable literal equality. -/
def Carrier : Type := Quotient literalSetoid

/-- Send an unrestricted raw code to its literal-equivalence class. -/
def ofCode (a : Nat) : Carrier := Quotient.mk literalSetoid a

/-- Exact equality of classes has no additional identifications. -/
theorem ofCode_eq_iff (a b : Nat) : ofCode a = ofCode b ↔ related a b := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (s := literalSetoid) h

/-- Composition on literal-equivalence classes. -/
def composition (a b : Carrier) : Carrier :=
  Quotient.liftOn₂ a b (fun x y => ofCode (comp x y)) (by
    intro x y x' y' hx hy
    exact Quotient.sound (s := literalSetoid) (related_comp hx hy))

/-- Pair formation on literal-equivalence classes. -/
def pairing (a b : Carrier) : Carrier :=
  Quotient.liftOn₂ a b (fun x y => ofCode (pairCode x y)) (by
    intro x y x' y' hx hy
    exact Quotient.sound (s := literalSetoid) (related_pair hx hy))

/-- SUM formation on literal-equivalence classes. -/
def summation (a b : Carrier) : Carrier :=
  Quotient.liftOn₂ a b (fun x y => ofCode (sumCode x y)) (by
    intro x y x' y' hx hy
    exact Quotient.sound (s := literalSetoid) (related_sum hx hy))

theorem composition_ofCode (a b : Nat) :
    composition (ofCode a) (ofCode b) = ofCode (comp a b) := rfl

theorem pairing_ofCode (a b : Nat) :
    pairing (ofCode a) (ofCode b) = ofCode (pairCode a b) := rfl

theorem summation_ofCode (a b : Nat) :
    summation (ofCode a) (ofCode b) = ofCode (sumCode a b) := rfl

/-- The distinguished zero and one classes coincide exactly upon refutation. -/
theorem zero_eq_one_iff_refutation :
    ofCode 0 = ofCode (comp 1 0) ↔ Nonempty (Calculus.Derivation 1) := by
  rw [ofCode_eq_iff]
  change Nonempty (Bare 59) ↔ Nonempty (Calculus.Derivation 1)
  exact HornErasure.full_target_iff_bare.symm

/-- Consistency separates the two distinguished classes, without being assumed. -/
theorem zero_ne_one_iff_consistency :
    ofCode 0 ≠ ofCode (comp 1 0) ↔ ¬ Nonempty (Calculus.Derivation 1) := by
  constructor
  · intro h hd
    exact h (zero_eq_one_iff_refutation.mpr hd)
  · intro h he
    exact h (zero_eq_one_iff_refutation.mp he)

end EFA303.Proof.LiteralQuotient
