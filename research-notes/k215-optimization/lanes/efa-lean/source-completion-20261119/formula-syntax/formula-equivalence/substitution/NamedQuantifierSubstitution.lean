module
public import Champion.EFA303.Proof.NamedSubstitutionTransport
public import Champion.EFA303.Proof.FoundationFormulaNegation

/-!
The actual frozen universal-substitution branches, including the short circuit.
Computed alpha proofs transport independently normalized whole/body formulas.
These finite proofs are not a renderer-choice comparison for Foundation.
-/

public section
namespace EFA1.FoundationSyntax
open EFA1.Syntax
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- A fresh retained quantifier permits the actual body substitution.
The absent-target short circuit is proved using actual substitution uniqueness. -/
theorem subst_all_of_success (a result : Formula) (label x : Nat) (u : Term)
    (different : label ≠ x) (fresh : label ∉ termVars u)
    (success : subst? a x u = some result) :
    subst? (.all label a) x u = some (.all label result) := by
  cases occurs : hasNat x (freeVars a) with
  | false =>
      have absent : x ∉ freeVars a := (hasNat_false_iff_not_mem x (freeVars a)).mp occurs
      have same : a = result :=
        Option.some.inj ((subst_eq_of_not_free a x u absent).symm.trans success)
      subst result
      simp only [subst?, occurs, Bool.not_false, Bool.or_true, ite_true]
  | true =>
      have comparison : (label == x) = false :=
        Bool.eq_false_iff.mpr (fun h => different (eq_of_beq h))
      have capture : hasNat label (termVars u) = false :=
        hasNat_false_of_not_mem label (termVars u) fresh
      simp only [subst?, comparison, occurs, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ite_false, capture, success]
      rfl

/-- Whole/body normalizations may choose different internal binders.
Actual alpha proofs, allCongr and successful partial substitutions compare them.
Only the retained displayed binder's ordinary substitution conditions remain. -/
def normalSubst_all (a : Formula) (label x : Nat) (u : Term)
    (wholeReserve bodyReserve : List Nat)
    (different : label ≠ x) (fresh : label ∉ termVars u) :
    Derivation (.imp (normalSubstResult (.all label a) x u wholeReserve).val
      (.all label (normalSubstResult a x u bodyReserve).val)) ×
    Derivation (.imp (.all label (normalSubstResult a x u bodyReserve).val)
      (normalSubstResult (.all label a) x u wholeReserve).val) :=
  let body := normalize a (normalSubstForbidden x u bodyReserve)
  let whole := normalize (.all label a) (normalSubstForbidden x u wholeReserve)
  let bodyInstance := normalSubstResult a x u bodyReserve
  let wholeInstance := normalSubstResult (.all label a) x u wholeReserve
  let bodySuccess : subst? (.all label body.result) x u =
      some (.all label bodyInstance.val) :=
    subst_all_of_success body.result bodyInstance.val label x u different fresh bodyInstance.property
  let forward : Derivation (.imp whole.result (.all label body.result)) :=
    compose whole.backward (allCongr label a body.result body.forward)
  let backward : Derivation (.imp (.all label body.result) whole.result) :=
    compose (allCongr label body.result a body.backward) whole.forward
  ⟨substituteFiniteImplication whole.result (.all label body.result)
      wholeInstance.val (.all label bodyInstance.val) x u
      forward wholeInstance.property bodySuccess,
    substituteFiniteImplication (.all label body.result) whole.result
      (.all label bodyInstance.val) wholeInstance.val x u
      backward bodySuccess wholeInstance.property⟩

/-- Existential compatibility is paid from the exact frozen neg/all/neg
definition and the actual universal and negation substitution results. -/
def normalSubst_exists (a : Formula) (label x : Nat) (u : Term)
    (wholeReserve bodyReserve : List Nat)
    (different : label ≠ x) (fresh : label ∉ termVars u) :
    Derivation (.imp (normalSubstResult (EFA1.existsFormula label a) x u wholeReserve).val
      (EFA1.existsFormula label (normalSubstResult a x u bodyReserve).val)) ×
    Derivation (.imp (EFA1.existsFormula label (normalSubstResult a x u bodyReserve).val)
      (normalSubstResult (EFA1.existsFormula label a) x u wholeReserve).val) := by
  have h := normalSubst_all (EFA1.neg a) label x u wholeReserve bodyReserve different fresh
  simp only [normalSubstResult_neg] at h
  simp only [EFA1.existsFormula, normalSubstResult_neg]
  exact ⟨negateImplication h.2, negateImplication h.1⟩

end EFA1.FoundationSyntax
