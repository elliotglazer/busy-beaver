module
public import Champion.EFA303.Proof.FoundationTerms
public import Foundation.Syntax.Predicate.Rew

/-!
Literal term renaming and readback of the actual Foundation bound-index map,
bound lift, free-variable shift and eigenvariable-opening operations.
All statements cover arbitrary Foundation terms; no injectivity is assumed.
This source-only module has not been compiled.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm)

/-- Replace every variable label in the literal frozen term grammar by its image. -/
def renameTerm (rho : Nat → Nat) : Term → Term
  | .zero => .zero
  | .var x => .var (rho x)
  | .succ a => .succ (renameTerm rho a)
  | .add a b => .add (renameTerm rho a) (renameTerm rho b)
  | .mul a b => .mul (renameTerm rho a) (renameTerm rho b)
  | .pow a b => .pow (renameTerm rho a) (renameTerm rho b)

/-- The identity name map preserves the exact frozen term. -/
theorem renameTerm_id (t : Term) : renameTerm id t = t := by
  induction t with
  | zero => rfl
  | var x => rfl
  | succ a ih => exact congrArg Term.succ ih
  | add a b iha ihb => exact congrArg₂ Term.add iha ihb
  | mul a b iha ihb => exact congrArg₂ Term.mul iha ihb
  | pow a b iha ihb => exact congrArg₂ Term.pow iha ihb

/-- Composition is literal, including noninjective name maps. -/
theorem renameTerm_comp (rho sigma : Nat → Nat) (t : Term) :
    renameTerm sigma (renameTerm rho t) = renameTerm (sigma ∘ rho) t := by
  induction t with
  | zero => rfl
  | var x => rfl
  | succ a ih => exact congrArg Term.succ ih
  | add a b iha ihb => exact congrArg₂ Term.add iha ihb
  | mul a b iha ihb => exact congrArg₂ Term.mul iha ihb
  | pow a b iha ihb => exact congrArg₂ Term.pow iha ihb

/-- Any map of bound indices is read by precomposing their names with that map. -/
theorem readTerm_map_bvars {n m : Nat} (names : Fin m → Nat)
    (indices : Fin n → Fin m) (t : FTerm n) :
    readTerm names (Rew.map indices id t) =
      readTerm (fun i => names (indices i)) t := by
  induction t with
  | bvar i => rfl
  | fvar x => rfl
  | func f ts ih =>
      cases f with
      | zero => rfl
      | succ => exact congrArg Term.succ (ih (firstIndex 0))
      | add => exact congrArg₂ Term.add (ih (firstIndex 1)) (ih secondIndex)
      | mul => exact congrArg₂ Term.mul (ih (firstIndex 1)) (ih secondIndex)
      | pow => exact congrArg₂ Term.pow (ih (firstIndex 1)) (ih secondIndex)

/-- Inserting an unused inner binder does not change term readback. -/
theorem readTerm_bShift {n : Nat} (names : Fin n → Nat) (label : Nat)
    (t : FTerm n) :
    readTerm (label :> names) (Rew.bShift t) = readTerm names t := by
  simpa only [Rew.bShift, Matrix.vecCons_succ] using
    readTerm_map_bvars (label :> names) Fin.succ t

/-- Renaming free names and bound labels together is exactly literal name renaming. -/
theorem readTerm_rewriteMap {n : Nat} (names : Fin n → Nat)
    (rho : Nat → Nat) (t : FTerm n) :
    readTerm (fun i => rho (names i)) (Rew.rewriteMap rho t) =
      renameTerm rho (readTerm names t) := by
  induction t with
  | bvar i => rfl
  | fvar x => rfl
  | func f ts ih =>
      cases f with
      | zero => rfl
      | succ => exact congrArg Term.succ (ih (firstIndex 0))
      | add => exact congrArg₂ Term.add (ih (firstIndex 1)) (ih secondIndex)
      | mul => exact congrArg₂ Term.mul (ih (firstIndex 1)) (ih secondIndex)
      | pow => exact congrArg₂ Term.pow (ih (firstIndex 1)) (ih secondIndex)

/-- The actual LK free-variable shift is the successor name map at term level. -/
theorem readTerm_shift {n : Nat} (names : Fin n → Nat) (t : FTerm n) :
    readTerm (fun i => Nat.succ (names i)) (Rew.shift t) =
      renameTerm Nat.succ (readTerm names t) :=
  readTerm_rewriteMap names Nat.succ t

/-- Foundation opens its last bound index as free zero and shifts every old free
name. This equality imposes no distinctness requirement on the retained labels. -/
theorem readTerm_free {n : Nat} (names : Fin n → Nat) (t : FTerm (n + 1)) :
    readTerm names (Rew.free t) =
      readTerm (names <: 0) (Rew.shift t) := by
  induction t with
  | bvar i =>
      cases i using Fin.lastCases with
      | last =>
          simp only [Rew.free_bvar_last, Rew.shift_bvar, readTerm,
            Matrix.rightConcat_last]
      | cast i =>
          simp only [Rew.free_bvar_castSucc, Rew.shift_bvar, readTerm,
            Matrix.rightConcat_castSucc]
  | fvar x => rfl
  | func f ts ih =>
      cases f with
      | zero => rfl
      | succ => exact congrArg Term.succ (ih (firstIndex 0))
      | add => exact congrArg₂ Term.add (ih (firstIndex 1)) (ih secondIndex)
      | mul => exact congrArg₂ Term.mul (ih (firstIndex 1)) (ih secondIndex)
      | pow => exact congrArg₂ Term.pow (ih (firstIndex 1)) (ih secondIndex)

end EFA1.FoundationSyntax