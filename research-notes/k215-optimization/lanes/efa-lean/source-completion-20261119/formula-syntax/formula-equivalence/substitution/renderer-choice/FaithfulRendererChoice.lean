module
public import Champion.EFA303.Proof.RendererAmbientFormulas

/-!
Faithful quantifier-renderer choice on the whole arbitrary Foundation carrier.
Both directions are finite frozen-calculus proofs computed from source data.
Actual prepared-substitution consumers align quantifiers at a computed fresh
label; the complete Foundation rewrite comparison is still a separate theorem.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

theorem readFormula_fresh_of_support {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (z : Nat) (boundFresh : ∀ i, names i ≠ z)
    (freeFresh : ¬ φ.FVar? z) : z ∉ freeVars (readFormula names φ) := by
  intro occurs
  rcases (readFormula_support names φ z).1 occurs with ⟨i, same⟩ | free
  · exact boundFresh i same
  · exact freeFresh free

/-- The requested faithful ALL renderer-choice proof. Retained labels may
repeat, and the equal-label case is included. No comparison is an input. -/
def faithfulRendererChoiceAll {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (a b : Nat)
    (aBound : ∀ i, names i ≠ a) (bBound : ∀ i, names i ≠ b)
    (aFree : ¬ body.FVar? a) (bFree : ¬ body.FVar? b) :
    Derivation (.imp (.all a (readFormula (a :> names) body))
      (.all b (readFormula (b :> names) body))) ×
    Derivation (.imp (.all b (readFormula (b :> names) body))
      (.all a (readFormula (a :> names) body))) := by
  by_cases same : a = b
  · subst b
    exact ⟨identity (.all a (readFormula (a :> names) body)),
      identity (.all a (readFormula (a :> names) body))⟩
  · have retained : ∀ i, (a :> names) i ≠ b := by
      intro i
      cases i using Fin.cases with
      | zero => exact same
      | succ i => exact bBound i
    have fresh := readFormula_fresh_of_support (a :> names) body b retained bFree
    have renamed := readFormula_renameAmbient (a :> names) body a b [] aFree
    have labels := renameLabels_head names a b aBound
    simp only [labels] at renamed
    exact rendererTrans
      (alphaNormalAll (readFormula (a :> names) body) a b [] same fresh)
      (rendererAll b renamed)

/-- The analogous existential comparison consumes the actual paid alpha proof. -/
def faithfulRendererChoiceExists {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (a b : Nat)
    (aBound : ∀ i, names i ≠ a) (bBound : ∀ i, names i ≠ b)
    (aFree : ¬ body.FVar? a) (bFree : ¬ body.FVar? b) :
    Derivation (.imp (EFA1.existsFormula a (readFormula (a :> names) body))
      (EFA1.existsFormula b (readFormula (b :> names) body))) ×
    Derivation (.imp (EFA1.existsFormula b (readFormula (b :> names) body))
      (EFA1.existsFormula a (readFormula (a :> names) body))) := by
  by_cases same : a = b
  · subst b
    exact ⟨identity (EFA1.existsFormula a (readFormula (a :> names) body)),
      identity (EFA1.existsFormula a (readFormula (a :> names) body))⟩
  · have retained : ∀ i, (a :> names) i ≠ b := by
      intro i
      cases i using Fin.cases with
      | zero => exact same
      | succ i => exact bBound i
    have fresh := readFormula_fresh_of_support (a :> names) body b retained bFree
    have renamed := readFormula_renameAmbient (a :> names) body a b [] aFree
    have labels := renameLabels_head names a b aBound
    simp only [labels] at renamed
    exact rendererTrans
      (alphaNormalExists (readFormula (a :> names) body) a b [] same fresh)
      (rendererExists b renamed)

/-- Replace the actual ALL readback selector by any faithfully fresh label. -/
def readFormula_all_with_label {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (label : Nat)
    (boundFresh : ∀ i, names i ≠ label) (freeFresh : ¬ body.FVar? label) :
    Derivation (.imp (readFormula names (.all body))
      (.all label (readFormula (label :> names) body))) ×
    Derivation (.imp (.all label (readFormula (label :> names) body))
      (readFormula names (.all body))) :=
  faithfulRendererChoiceAll names body (binderName names body) label
    (fun i => Ne.symm (binderName_ne names body i)) boundFresh
    (binderName_not_free names body) freeFresh

def readFormula_exists_with_label {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (label : Nat)
    (boundFresh : ∀ i, names i ≠ label) (freeFresh : ¬ body.FVar? label) :
    Derivation (.imp (readFormula names (.exs body))
      (EFA1.existsFormula label (readFormula (label :> names) body))) ×
    Derivation (.imp (EFA1.existsFormula label (readFormula (label :> names) body))
      (readFormula names (.exs body))) :=
  faithfulRendererChoiceExists names body (binderName names body) label
    (fun i => Ne.symm (binderName_ne names body i)) boundFresh
    (binderName_not_free names body) freeFresh

/-- Reserve target/replacement support, ambient labels, actual body free names
and any further finite names (for example, a rewritten body's free support). -/
def commonRendererLabel {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1))
    (x : Nat) (u : Term) (reserve : List Nat) : Nat :=
  freshName (x :: (termVars u ++ (Matrix.toList names ++ (body.fvarList ++ reserve))))

theorem commonRendererLabel_fresh {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (x : Nat) (u : Term) (reserve : List Nat) :
    let z := commonRendererLabel names body x u reserve
    z ≠ x ∧ z ∉ termVars u ∧ (∀ i, names i ≠ z) ∧ ¬ body.FVar? z ∧ z ∉ reserve := by
  let z := commonRendererLabel names body x u reserve
  have absent : z ≠ x ∧ z ∉ termVars u ∧ z ∉ Matrix.toList names ∧
      z ∉ body.fvarList ∧ z ∉ reserve := by
    simpa only [List.mem_cons, List.mem_append, not_or] using
      freshName_not_mem (x :: (termVars u ++ (Matrix.toList names ++ (body.fvarList ++ reserve))))
  refine ⟨absent.1, absent.2.1, ?_, ?_, absent.2.2.2.2⟩
  · intro i same
    exact absent.2.2.1 (Matrix.mem_toList_iff.mpr ⟨i, same⟩)
  · intro occurs
    exact absent.2.2.2.1 (Semiformula.mem_fvarList_iff_fvar?.mpr occurs)

/-- The exact previous prepared ALL output is transported to a computed
faithful common binder and the actual prepared body result. All side
conditions are produced here; no alpha or capture certificate is supplied. -/
def prepared_all_common {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1))
    (x : Nat) (u : Term) (reserve : List Nat) :
    let z := commonRendererLabel names body x u reserve
    Derivation (.imp (preparedSubstitution names (.all body) x u).val
      (.all z (normalSubstResult (readFormula (z :> names) body) x u []).val)) ×
    Derivation (.imp (.all z (normalSubstResult (readFormula (z :> names) body) x u []).val)
      (preparedSubstitution names (.all body) x u).val) := by
  let z := commonRendererLabel names body x u reserve
  have fresh := commonRendererLabel_fresh names body x u reserve
  let choice := readFormula_all_with_label names body z fresh.2.2.1 fresh.2.2.2.1
  let source := readFormula names (.all body)
  let common : Formula := .all z (readFormula (z :> names) body)
  let sourceReserve := (Semiformula.all body).fvarList ++ Matrix.toList names
  have forward := normalSubstituteImplication source common choice.1 x u sourceReserve reserve
  have backward := normalSubstituteImplication common source choice.2 x u reserve sourceReserve
  have h := rendererTrans ⟨forward, backward⟩
    (normalSubst_all (readFormula (z :> names) body) z x u reserve [] fresh.1 fresh.2.1)
  simpa only [source, sourceReserve, normalSubstResult_eq_prepared] using h

/-- The existential source branch has the same fully computed consumer. -/
def prepared_exists_common {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1))
    (x : Nat) (u : Term) (reserve : List Nat) :
    let z := commonRendererLabel names body x u reserve
    Derivation (.imp (preparedSubstitution names (.exs body) x u).val
      (EFA1.existsFormula z (normalSubstResult (readFormula (z :> names) body) x u []).val)) ×
    Derivation (.imp
      (EFA1.existsFormula z (normalSubstResult (readFormula (z :> names) body) x u []).val)
      (preparedSubstitution names (.exs body) x u).val) := by
  let z := commonRendererLabel names body x u reserve
  have fresh := commonRendererLabel_fresh names body x u reserve
  let choice := readFormula_exists_with_label names body z fresh.2.2.1 fresh.2.2.2.1
  let source := readFormula names (.exs body)
  let common := EFA1.existsFormula z (readFormula (z :> names) body)
  let sourceReserve := (Semiformula.exs body).fvarList ++ Matrix.toList names
  have forward := normalSubstituteImplication source common choice.1 x u sourceReserve reserve
  have backward := normalSubstituteImplication common source choice.2 x u reserve sourceReserve
  have h := rendererTrans ⟨forward, backward⟩
    (normalSubst_exists (readFormula (z :> names) body) z x u reserve [] fresh.1 fresh.2.1)
  simpa only [source, sourceReserve, normalSubstResult_eq_prepared] using h

end EFA1.FoundationSyntax
