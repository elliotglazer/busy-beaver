module
public import Champion.EFA303.Proof.RendererAlphaPreparation

/-!
Literal substitution of ambient labels in arbitrary Foundation term readback.
The actual Foundation free name being replaced must be absent. Retained label
vectors may repeat; the replacement map need not be injective.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization

def renameLabels {n : Nat} (names : Fin n → Nat) (x y : Nat) : Fin n → Nat :=
  fun i => if names i = x then y else names i

theorem renameLabels_head {n : Nat} (names : Fin n → Nat) (a b : Nat)
    (fresh : ∀ i, names i ≠ a) :
    renameLabels (a :> names) a b = b :> names := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [renameLabels, Matrix.vecCons_zero, if_pos rfl]
  | succ i => simp only [renameLabels, Matrix.vecCons_succ, if_neg (fresh i)]

theorem renameLabels_cons_of_ne {n : Nat} (names : Fin n → Nat) (label x y : Nat)
    (different : label ≠ x) :
    renameLabels (label :> names) x y = label :> renameLabels names x y := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [renameLabels, Matrix.vecCons_zero, if_neg different]
  | succ i => rfl

theorem readTerm_renameLabels {n : Nat} (names : Fin n → Nat) (x y : Nat)
    (t : FTerm n) (free : ¬ t.FVar? x) :
    readTerm (renameLabels names x y) t =
      substTerm (readTerm names t) x (.var y) := by
  revert free
  induction t with
  | bvar i =>
      intro _
      by_cases same : names i = x
      · simp only [readTerm, renameLabels, substTerm, if_pos same]
      · simp only [readTerm, renameLabels, substTerm, if_neg same]
  | fvar z =>
      intro free
      have different : z ≠ x := fun same =>
        free ((Semiterm.fvar?_fvar z x).mpr same)
      change Term.var z = if z = x then Term.var y else Term.var z
      exact (if_neg different).symm
  | func f ts ih =>
      intro free
      have childFree : ∀ i, ¬ (ts i).FVar? x := fun i occurs =>
        free ((Semiterm.fvar?_func x f ts).mpr ⟨i, occurs⟩)
      cases f with
      | zero => rfl
      | succ => exact congrArg Term.succ (ih (firstIndex 0) (childFree (firstIndex 0)))
      | add => exact congrArg₂ Term.add
          (ih (firstIndex 1) (childFree (firstIndex 1))) (ih secondIndex (childFree secondIndex))
      | mul => exact congrArg₂ Term.mul
          (ih (firstIndex 1) (childFree (firstIndex 1))) (ih secondIndex (childFree secondIndex))
      | pow => exact congrArg₂ Term.pow
          (ih (firstIndex 1) (childFree (firstIndex 1))) (ih secondIndex (childFree secondIndex))

theorem normalSubstResult_falsum (x y : Nat) (reserve : List Nat) :
    (normalSubstResult .falsum x (.var y) reserve).val = .falsum :=
  Option.some.inj ((normalSubstResult .falsum x (.var y) reserve).property.symm.trans rfl)

/-- The actual normalizer leaves atoms unchanged; actual substitution is the
ambient-label operation when the source's free name is absent. -/
theorem normalSubst_readAtom_ambient {n k : Nat} (names : Fin n → Nat) (x y : Nat)
    (r : RelationSymbol k) (ts : Fin k → FTerm n) (reserve : List Nat)
    (free : ¬ (Semiformula.rel r ts).FVar? x) :
    (normalSubstResult (readAtom names r ts) x (.var y) reserve).val =
      readAtom (renameLabels names x y) r ts := by
  have childFree : ∀ i, ¬ (ts i).FVar? x := fun i occurs =>
    free (Semiformula.fvar?_rel.mpr ⟨i, occurs⟩)
  apply Option.some.inj
  apply (normalSubstResult (readAtom names r ts) x (.var y) reserve).property.symm.trans
  cases r <;>
    simp only [readAtom, normalize, atomic, subst?,
      readTerm_renameLabels names x y _ (childFree (firstIndex 1)),
      readTerm_renameLabels names x y _ (childFree secondIndex)]
  
end EFA1.FoundationSyntax
