module
public import Champion.EFA303.Proof.FoundationFormulaOperations
public import Champion.EFA303.Proof.CaptureAvoidingInstantiation

/-!
Proof-producing preparation for named substitution on arbitrary Foundation
readback. Both alpha directions and the actual partial-substitution result are
computed from existing proofs. This does not yet compare that result with
readback after Foundation substitution.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.CaptureAvoidingInstantiation

/-- Explicit names reserved for the next operation: the substituted label,
replacement variables, actual Foundation free names and active bound labels. -/
def readbackForbidden {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (x : Nat) (u : Term) : List Nat :=
  x :: (termVars u ++ (φ.fvarList ++ Matrix.toList names))

/-- Actual finite alpha proofs in both directions, fresh globally distinct
binders, and computed syntax, obtained from the existing uniform normalizer. -/
def prepareReadFormula {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (x : Nat) (u : Term) :
    Normalized (readFormula names φ) (readbackForbidden names φ x u) :=
  normalize (readFormula names φ) (readbackForbidden names φ x u)

/-- Prepared binders avoid replacement variables; no capture premise is assumed. -/
theorem prepareReadFormula_fresh_term {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) :
    ∀ i, i ∈ boundNames (prepareReadFormula names φ x u).result → i ∉ termVars u := by
  intro i bound occurs
  apply (prepareReadFormula names φ x u).fresh i bound
  exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl occurs)))

theorem prepareReadFormula_fresh_target {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) :
    x ∉ boundNames (prepareReadFormula names φ x u).result := by
  intro occurs
  exact (prepareReadFormula names φ x u).fresh x occurs List.mem_cons_self

theorem prepareReadFormula_fresh_ambient {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) (j : Fin n) :
    names j ∉ boundNames (prepareReadFormula names φ x u).result := by
  intro bound
  apply (prepareReadFormula names φ x u).fresh (names j) bound
  apply List.mem_cons.mpr
  apply Or.inr
  apply List.mem_append.mpr
  apply Or.inr
  apply List.mem_append.mpr
  exact Or.inr (Matrix.mem_toList_iff.mpr ⟨j, rfl⟩)

theorem prepareReadFormula_fresh_free {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) (z : Nat) (free : φ.FVar? z) :
    z ∉ boundNames (prepareReadFormula names φ x u).result := by
  intro bound
  apply (prepareReadFormula names φ x u).fresh z bound
  exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
    (List.mem_append.mpr (Or.inl (Semiformula.mem_fvarList_iff_fvar?.mpr free))))))

/-- The complete preparation preserves exactly the old named free variables. -/
theorem mem_freeVars_prepareReadFormula_iff {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) (z : Nat) :
    z ∈ freeVars (prepareReadFormula names φ x u).result ↔
      z ∈ freeVars (readFormula names φ) :=
  EFA1.Proof.NormalizationFreeVars.mem_freeVars_normalize_iff
    (readFormula names φ) (readbackForbidden names φ x u) z

/-- The actual partial named substitution succeeds on the computed alpha form.
Its result is extracted by pattern matching, not supplied as a hypothesis. -/
def preparedSubstitution {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (x : Nat) (u : Term) :
    {b : Formula // subst? (prepareReadFormula names φ x u).result x u = some b} :=
  substResultOfBoundFresh (prepareReadFormula names φ x u).result x u
    (prepareReadFormula_fresh_term names φ x u)

/-- A real input named theorem is transported through alpha, generalized and
instantiated using the exact successful substitution. This is a proof consumer,
not a premise asserting LK reflection or either frozen endpoint. -/
def instantiatePreparedReadback {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (p : Derivation (readFormula names φ)) (x : Nat) (u : Term) :
    Derivation (preparedSubstitution names φ x u).val :=
  let normalized : Derivation (prepareReadFormula names φ x u).result :=
    Derivation.mp p (prepareReadFormula names φ x u).forward
  let quantified := Derivation.generalize x normalized
  let specialized := Derivation.instantiate x (prepareReadFormula names φ x u).result
    (preparedSubstitution names φ x u).val u (preparedSubstitution names φ x u).property
  Derivation.mp quantified specialized

/-- Alpha preparation also preserves the actual LK eigenvariable side condition. -/
theorem prepared_shift_eigenfresh (φ : FFormula 0) (x : Nat) (u : Term) :
    0 ∉ freeVars (prepareReadFormula Fin.elim0 (Semiformula.shift φ) x u).result := by
  intro occurs
  exact readFormula_shift_eigenfresh φ
    ((mem_freeVars_prepareReadFormula_iff Fin.elim0 (Semiformula.shift φ) x u 0).mp occurs)

/-- The frozen export rule directly consumes the prepared eigenvariable fact. -/
def exportPreparedShiftedReadback (φ : FFormula 0) (x : Nat) (u : Term) (b : Formula) :
    Derivation (.imp
      (.all 0 (.imp (prepareReadFormula Fin.elim0 (Semiformula.shift φ) x u).result b))
      (.imp (prepareReadFormula Fin.elim0 (Semiformula.shift φ) x u).result (.all 0 b))) :=
  Derivation.exportImp 0 (prepareReadFormula Fin.elim0 (Semiformula.shift φ) x u).result b
    (prepared_shift_eigenfresh φ x u)

end EFA1.FoundationSyntax
