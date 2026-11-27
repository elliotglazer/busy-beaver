module
public import Champion.EFA303.Proof.NamedQuantifierSubstitution
public import Champion.EFA303.Proof.FoundationFormulaImplication

/-!
Capture-aware named substitution of the arbitrary-formula NNF comparisons.
All normal forms, successful partial substitutions and comparison proofs are
computed. These are not yet comparisons with Foundation rewAux/subst.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiformula)
open EFA1.Proof.NamedContextCongruence

/-- Actual normalized substitutions preserve the all-constructor negation
comparison, even when their two reservations select different bound names. -/
def normalSubst_readFormula_neg {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (x : Nat) (u : Term) (leftReserve rightReserve : List Nat) :
    Derivation (.imp
      (normalSubstResult (readFormula names (Semiformula.neg φ)) x u leftReserve).val
      (EFA1.neg (normalSubstResult (readFormula names φ) x u rightReserve).val)) ×
    Derivation (.imp
      (EFA1.neg (normalSubstResult (readFormula names φ) x u rightReserve).val)
      (normalSubstResult (readFormula names (Semiformula.neg φ)) x u leftReserve).val) := by
  let h := readFormula_neg names φ
  have forward := normalSubstituteImplication
    (readFormula names (Semiformula.neg φ)) (EFA1.neg (readFormula names φ))
    h.1 x u leftReserve rightReserve
  have backward := normalSubstituteImplication
    (EFA1.neg (readFormula names φ)) (readFormula names (Semiformula.neg φ))
    h.2 x u rightReserve leftReserve
  rw [normalSubstResult_neg] at forward backward
  exact ⟨forward, backward⟩

/-- Whole-formula negation compatibility for the EXACT existing preparedSubstitution
outputs, with arbitrary Foundation input, bound labels and replacement term. -/
def preparedSubstitution_neg {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (x : Nat) (u : Term) :
    Derivation (.imp (preparedSubstitution names (Semiformula.neg φ) x u).val
      (EFA1.neg (preparedSubstitution names φ x u).val)) ×
    Derivation (.imp (EFA1.neg (preparedSubstitution names φ x u).val)
      (preparedSubstitution names (Semiformula.neg φ) x u).val) := by
  have h := normalSubst_readFormula_neg names φ x u
    ((Semiformula.neg φ).fvarList ++ Matrix.toList names)
    (φ.fvarList ++ Matrix.toList names)
  simpa only [normalSubstResult_eq_prepared] using h

/-- The actual complementary-pair instance survives computed capture avoidance. -/
def preparedSubstitution_complementary {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) :
    Derivation (.imp (EFA1.neg (preparedSubstitution names φ x u).val)
      (preparedSubstitution names (Semiformula.neg φ) x u).val) :=
  (preparedSubstitution_neg names φ x u).2

/-- Actual implication compatibility with separate computed binder choices.
No equality of the three normalizer results is assumed or needed. -/
def normalSubst_readFormula_imp {n : Nat} (names : Fin n → Nat) (φ ψ : FFormula n)
    (x : Nat) (u : Term) (wholeReserve leftReserve rightReserve : List Nat) :
    Derivation (.imp
      (normalSubstResult (readFormula names (.or (Semiformula.neg φ) ψ)) x u wholeReserve).val
      (.imp (normalSubstResult (readFormula names φ) x u leftReserve).val
        (normalSubstResult (readFormula names ψ) x u rightReserve).val)) ×
    Derivation (.imp
      (.imp (normalSubstResult (readFormula names φ) x u leftReserve).val
        (normalSubstResult (readFormula names ψ) x u rightReserve).val)
      (normalSubstResult (readFormula names (.or (Semiformula.neg φ) ψ)) x u wholeReserve).val) :=
  let A := readFormula names φ
  let B := readFormula names ψ
  let source := readFormula names (.or (Semiformula.neg φ) ψ)
  let comparison := readFormula_imp names φ ψ
  let forward := normalSubstituteImplication source (.imp A B)
    comparison.1 x u wholeReserve []
  let backward := normalSubstituteImplication (.imp A B) source
    comparison.2 x u [] wholeReserve
  let decomposed := normalSubst_imp A B x u [] leftReserve rightReserve
  ⟨compose forward decomposed.1, compose decomposed.2 backward⟩

/-- Implication compatibility for the literal earlier preparedSubstitution
operation, over arbitrary Foundation formulas, rather than encoded formulas. -/
def preparedSubstitution_imp {n : Nat} (names : Fin n → Nat) (φ ψ : FFormula n)
    (x : Nat) (u : Term) :
    Derivation (.imp (preparedSubstitution names (.or (Semiformula.neg φ) ψ) x u).val
      (.imp (preparedSubstitution names φ x u).val (preparedSubstitution names ψ x u).val)) ×
    Derivation (.imp
      (.imp (preparedSubstitution names φ x u).val (preparedSubstitution names ψ x u).val)
      (preparedSubstitution names (.or (Semiformula.neg φ) ψ) x u).val) := by
  have h := normalSubst_readFormula_imp names φ ψ x u
    ((Semiformula.or (Semiformula.neg φ) ψ).fvarList ++ Matrix.toList names)
    (φ.fvarList ++ Matrix.toList names) (ψ.fvarList ++ Matrix.toList names)
  simpa only [normalSubstResult_eq_prepared] using h

/-- Frozen minor-first MP consumes the actual computed whole-formula comparison. -/
def preparedSubstitution_mp {n : Nat} (names : Fin n → Nat) (φ ψ : FFormula n)
    (x : Nat) (u : Term)
    (minor : Derivation (preparedSubstitution names φ x u).val)
    (major : Derivation (preparedSubstitution names (.or (Semiformula.neg φ) ψ) x u).val) :
    Derivation (preparedSubstitution names ψ x u).val :=
  Derivation.mp minor (Derivation.mp major (preparedSubstitution_imp names φ ψ x u).1)

/-- Changing the earlier readback reservation is also paid by a finite proof;
the original exact prepared output is one endpoint of this actual consumer. -/
def preparedSubstitution_change_reserve {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) (reserve : List Nat) :
    Derivation (.imp (preparedSubstitution names φ x u).val
      (normalSubstResult (readFormula names φ) x u reserve).val) ×
    Derivation (.imp (normalSubstResult (readFormula names φ) x u reserve).val
      (preparedSubstitution names φ x u).val) := by
  have h := normalSubst_choice (readFormula names φ) x u
    (φ.fvarList ++ Matrix.toList names) reserve
  simpa only [normalSubstResult_eq_prepared] using h

/-- A named universal body built from arbitrary readback consumes the actual all law.
Its two freshness premises are ordinary substitution admissibility conditions;
comparison with the renderer's original binder is deliberately not assumed. -/
def substituted_common_all {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1))
    (label x : Nat) (u : FTerm n) (wholeReserve bodyReserve : List Nat)
    (different : label ≠ x) (fresh : label ∉ termVars (readTerm names u)) :
    Derivation (.imp
      (normalSubstResult (.all label (readFormula (label :> names) body))
        x (readTerm names u) wholeReserve).val
      (.all label (normalSubstResult (readFormula (label :> names) body)
        x (readTerm (label :> names) (FFL.FirstOrder.Rew.bShift u)) bodyReserve).val)) ×
    Derivation (.imp
      (.all label (normalSubstResult (readFormula (label :> names) body)
        x (readTerm (label :> names) (FFL.FirstOrder.Rew.bShift u)) bodyReserve).val)
      (normalSubstResult (.all label (readFormula (label :> names) body))
        x (readTerm names u) wholeReserve).val) := by
  simp only [readTerm_bShift]
  exact normalSubst_all (readFormula (label :> names) body)
    label x (readTerm names u) wholeReserve bodyReserve different fresh

/-- The named existential-body consumer retains the actual bound-shifted
replacement required by Foundation q; no renderer identity is smuggled in. -/
def substituted_common_exists {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (label x : Nat) (u : FTerm n)
    (wholeReserve bodyReserve : List Nat)
    (different : label ≠ x) (fresh : label ∉ termVars (readTerm names u)) :
    Derivation (.imp
      (normalSubstResult (EFA1.existsFormula label (readFormula (label :> names) body))
        x (readTerm names u) wholeReserve).val
      (EFA1.existsFormula label (normalSubstResult (readFormula (label :> names) body)
        x (readTerm (label :> names) (FFL.FirstOrder.Rew.bShift u)) bodyReserve).val)) ×
    Derivation (.imp
      (EFA1.existsFormula label (normalSubstResult (readFormula (label :> names) body)
        x (readTerm (label :> names) (FFL.FirstOrder.Rew.bShift u)) bodyReserve).val)
      (normalSubstResult (EFA1.existsFormula label (readFormula (label :> names) body))
        x (readTerm names u) wholeReserve).val) := by
  simp only [readTerm_bShift]
  exact normalSubst_exists (readFormula (label :> names) body)
    label x (readTerm names u) wholeReserve bodyReserve different fresh

end EFA1.FoundationSyntax
