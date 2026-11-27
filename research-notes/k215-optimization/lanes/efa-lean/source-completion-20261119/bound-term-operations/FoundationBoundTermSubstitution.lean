module
public import Champion.EFA303.Proof.FoundationTermRenaming

/-!
Bound-variable substitution and its actual Foundation quantifier lift.
The removed last index has a name fresh from retained bound labels and actual
free names of the input term. The replacement term is unrestricted.
This source-only module has not been compiled.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm)

/-- Removing the last bound variable is the literal frozen named substitution.
Only the removed label must be fresh; retained labels may repeat. -/
theorem readTerm_subst_last {n : Nat} (names : Fin n → Nat) (x : Nat)
    (u : FTerm n) (t : FTerm (n + 1))
    (boundFresh : ∀ i : Fin n, names i ≠ x)
    (freeFresh : ¬ t.FVar? x) :
    readTerm names (Rew.subst (Semiterm.bvar <: u) t) =
      substTerm (readTerm (names <: x) t) x (readTerm names u) := by
  revert freeFresh
  induction t with
  | bvar i =>
      intro _
      cases i using Fin.lastCases with
      | last =>
          simp only [Rew.subst_bvar, Matrix.rightConcat_last, readTerm,
            substTerm, if_pos rfl]
      | cast i =>
          simp only [Rew.subst_bvar, Matrix.rightConcat_castSucc, readTerm,
            substTerm, if_neg (boundFresh i)]
  | fvar y =>
      intro freeFresh
      have different : y ≠ x := by
        intro same
        exact freeFresh ((Semiterm.fvar?_fvar y x).mpr same)
      change Term.var y =
        if y = x then readTerm names u else Term.var y
      exact (if_neg different).symm
  | func f ts ih =>
      intro freeFresh
      have childFresh : ∀ i, ¬ (ts i).FVar? x := by
        intro i occurs
        exact freeFresh ((Semiterm.fvar?_func x f ts).mpr ⟨i, occurs⟩)
      cases f with
      | zero => rfl
      | succ =>
          exact congrArg Term.succ (ih (firstIndex 0) (childFresh (firstIndex 0)))
      | add =>
          exact congrArg₂ Term.add
            (ih (firstIndex 1) (childFresh (firstIndex 1)))
            (ih secondIndex (childFresh secondIndex))
      | mul =>
          exact congrArg₂ Term.mul
            (ih (firstIndex 1) (childFresh (firstIndex 1)))
            (ih secondIndex (childFresh secondIndex))
      | pow =>
          exact congrArg₂ Term.pow
            (ih (firstIndex 1) (childFresh (firstIndex 1)))
            (ih secondIndex (childFresh secondIndex))

/-- With a single bound index, the retained-bound freshness condition disappears. -/
theorem readTerm_subst_one (x : Nat) (u : FTerm 0) (t : FTerm 1)
    (freeFresh : ¬ t.FVar? x) :
    readTerm Fin.elim0 (Rew.subst (fun _ : Fin 1 => u) t) =
      substTerm (readTerm (fun _ : Fin 1 => x) t) x (readTerm Fin.elim0 u) := by
  have vector :
      (Semiterm.bvar <: u : Fin 1 → FTerm 0) = (fun _ : Fin 1 => u) := by
    funext i
    cases i using Fin.lastCases with
    | last => exact Matrix.rightConcat_last
    | cast j => exact Fin.elim0 j
  have labels :
      (Fin.elim0 <: x : Fin 1 → Nat) = (fun _ : Fin 1 => x) := by
    funext i
    cases i using Fin.lastCases with
    | last => exact Matrix.rightConcat_last
    | cast j => exact Fin.elim0 j
  simpa only [vector, labels] using
    readTerm_subst_last Fin.elim0 x u t (fun i => Fin.elim0 i) freeFresh

/-- Lifting last-index substitution preserves the new inner bound index and
lifts the replacement. This is the exact q operation used under quantifiers. -/
theorem q_subst_last {n : Nat} (u : FTerm n) :
    (Rew.subst (Semiterm.bvar <: u)).q =
      Rew.subst (Semiterm.bvar <: Rew.bShift u) := by
  rw [Rew.q_subst]
  apply congrArg Rew.subst
  funext i
  cases i using Fin.cases with
  | zero =>
      simp only [Matrix.vecCons_zero, Matrix.rightConcat_zero]
  | succ j =>
      simp only [Matrix.vecCons_succ, Function.comp_apply]
      cases j using Fin.lastCases with
      | last => simp only [Matrix.rightConcat_last]
      | cast j =>
          simp only [Matrix.rightConcat_castSucc, Rew.bShift_bvar,
            Fin.succ_castSucc]

/-- The readback law survives one real quantifier lift, consuming both q_subst_last
and bound-lift readback. The input remains an arbitrary Foundation term. -/
theorem readTerm_q_subst_last {n : Nat} (names : Fin n → Nat)
    (x label : Nat) (u : FTerm n) (t : FTerm (n + 1 + 1))
    (boundFresh : ∀ i : Fin n, names i ≠ x) (labelFresh : label ≠ x)
    (freeFresh : ¬ t.FVar? x) :
    readTerm (label :> names) ((Rew.subst (Semiterm.bvar <: u)).q t) =
      substTerm (readTerm ((label :> names) <: x) t) x (readTerm names u) := by
  have liftedFresh : ∀ i : Fin (n + 1), (label :> names) i ≠ x := by
    intro i
    cases i using Fin.cases with
    | zero => exact labelFresh
    | succ i => exact boundFresh i
  rw [q_subst_last,
    readTerm_subst_last (label :> names) x (Rew.bShift u) t liftedFresh freeFresh,
    readTerm_bShift]

end EFA1.FoundationSyntax