module
public import Champion.EFA303.Proof.FoundationLastSubstitutionComparison

/-!
Consumers of the exact last-index comparison. These construct finite frozen
EFA1 derivations and do not change any frozen endpoint or assert LK reflection.
No source in this packet has been elaborated.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- The previous prepared output is literally the source side of the pair. -/
def preparedSubstitution_substLast {n : Nat} (names : Fin n → Nat)
    (φ : FFormula (n + 1)) (x : Nat) (u : FTerm n)
    (boundFresh : ∀ i, names i ≠ x) (freeFresh : ¬ φ.FVar? x) :
    Derivation (.imp (preparedSubstitution (names <: x) φ x (readTerm names u)).val
      (readFormula names (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))) ×
    Derivation (.imp
      (readFormula names (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))
      (preparedSubstitution (names <: x) φ x (readTerm names u)).val) := by
  simpa only [normalSubstResult_eq_prepared] using
    normalSubst_readFormula_substLast names φ x u
      (φ.fvarList ++ Matrix.toList (names <: x)) boundFresh freeFresh

/-- Actual finite instantiation from a named universal over the last-index
readback. Every internal renaming and substitution success proof is constructed. -/
def instantiateReadback_substLast {n : Nat} (names : Fin n → Nat)
    (φ : FFormula (n + 1)) (x : Nat) (u : FTerm n) (reserve : List Nat)
    (boundFresh : ∀ i, names i ≠ x) (freeFresh : ¬ φ.FVar? x) :
    Derivation (.imp (.all x (readFormula (names <: x) φ))
      (readFormula names (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))) :=
  let a := readFormula (names <: x) φ
  let replacement := readTerm names u
  let normal := normalize a (normalSubstForbidden x replacement reserve)
  let result := normalSubstResult a x replacement reserve
  let normalized : Derivation (.imp (.all x a) (.all x normal.result)) :=
    allCongr x a normal.result normal.forward
  let instantiated : Derivation (.imp (.all x normal.result) result.val) :=
    Derivation.instantiate x normal.result result.val replacement result.property
  compose normalized (compose instantiated
    (normalSubst_readFormula_substLast names φ x u reserve boundFresh freeFresh).1)

/-- At bound arity zero, the actual Foundation outer universal introduces the
only index, which is also the last one. This is not claimed at arbitrary arity. -/
def instantiateFoundationAll_substLast (φ : FFormula 1) (x : Nat) (u : FTerm 0)
    (reserve : List Nat) (freeFresh : ¬ φ.FVar? x) :
    Derivation (.imp (readFormula Fin.elim0 (.all φ))
      (readFormula Fin.elim0
        (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))) := by
  have labels : (x :> (Fin.elim0 : Fin 0 → Nat)) = (Fin.elim0 <: x) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  have choice := readFormula_all_with_label Fin.elim0 φ x
    (fun i => Fin.elim0 i) freeFresh
  rw [labels] at choice
  exact compose choice.1
    (instantiateReadback_substLast Fin.elim0 φ x u reserve
      (fun i => Fin.elim0 i) freeFresh)

/-- A canonical fresh source name discharges the sole free-name restriction
for actual closed-arity Foundation universal instantiation. -/
def instantiateFoundationAll_substLast_fresh (φ : FFormula 1) (u : FTerm 0)
    (reserve : List Nat) :
    Derivation (.imp (readFormula Fin.elim0 (.all φ))
      (readFormula Fin.elim0
        (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))) :=
  instantiateFoundationAll_substLast φ (binderName Fin.elim0 φ) u reserve
    (binderName_not_free Fin.elim0 φ)

end EFA1.FoundationSyntax