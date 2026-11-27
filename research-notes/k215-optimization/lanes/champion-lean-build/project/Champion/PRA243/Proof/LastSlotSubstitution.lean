module

public import Champion.PRA243.Proof.PrefixRewriting

/-!
The exact last-slot action of the two-cast/qpow map from PrefixRewriting.
All lower bound variables and all free variables are fixed; the final bound
variable is replaced by the actual witness lifted from arity zero.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Lift an arity-zero term without changing any free variable or function symbol. -/
def liftWitness (k : Nat) (t : SyntacticTerm L) : SyntacticSemiterm L k :=
  Rew.map Fin.elim0 id t

theorem liftWitness_zero (t : SyntacticTerm L) : liftWitness 0 t = t := by
  have h : (Rew.map Fin.elim0 id : Rew L Nat 0 Nat 0) = Rew.id := by
    apply Rew.ext
    · intro i
      exact Fin.elim0 i
    · intro x
      rfl
  exact (Rew.ext' h t).trans (Rew.id_app t)

theorem liftWitness_succ (k : Nat) (t : SyntacticTerm L) :
    liftWitness (k + 1) t = Rew.bShift (liftWitness k t) := by
  have h :
      (Rew.bShift : Rew L Nat k Nat (k + 1)).comp
        (Rew.map Fin.elim0 id : Rew L Nat 0 Nat k) =
      (Rew.map Fin.elim0 id : Rew L Nat 0 Nat (k + 1)) := by
    apply Rew.ext
    · intro i
      exact Fin.elim0 i
    · intro x
      rfl
  exact (Rew.ext' h t).symm

/-- The exact composite map already exposed by the checked prefix theorem. -/
def witnessMap (k : Nat) (t : SyntacticTerm L) : Rew L Nat (k + 1) Nat k :=
  (Rew.cast (Nat.zero_add k)).comp
    (((Rew.subst (fun _ : Fin 1 => t)).qpow k).comp
      (Rew.cast (Nat.add_comm k 1)))

theorem witnessMap_zero (t : SyntacticTerm L) :
    witnessMap 0 t = Rew.subst (fun _ : Fin 1 => t) := by
  simp only [witnessMap, Rew.qpow_zero, Rew.cast_eq_id,
    Rew.id_comp, Rew.comp_id]

/-- Increasing the prefix protects one more binder by exactly the original q. -/
theorem witnessMap_succ (k : Nat) (t : SyntacticTerm L) :
    witnessMap (k + 1) t = (witnessMap k t).q := by
  simp only [witnessMap, Rew.qpow_succ, Rew.q_comp, Rew.q_cast]

/-- Every original bound slot strictly below the last one is fixed. -/
theorem witnessMap_lower (t : SyntacticTerm L) (k : Nat) :
    ∀ i : Fin k,
      witnessMap k t (Semiterm.bvar i.castSucc) = Semiterm.bvar i := by
  induction k with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ k ih =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change witnessMap (k + 1) t (Semiterm.bvar (0 : Fin ((k + 1) + 1))) =
          Semiterm.bvar (0 : Fin (k + 1))
        rw [witnessMap_succ, Rew.q_bvar_zero]
      · change witnessMap (k + 1) t (Semiterm.bvar j.castSucc.succ) =
          Semiterm.bvar j.succ
        rw [witnessMap_succ, Rew.q_bvar_succ, ih j, Rew.bShift_bvar]

/-- The final original bound slot receives the actual witness, lifted by k. -/
theorem witnessMap_last (t : SyntacticTerm L) (k : Nat) :
    witnessMap k t (Semiterm.bvar (Fin.last k)) = liftWitness k t := by
  induction k with
  | zero =>
      rw [witnessMap_zero, Rew.subst_bvar, liftWitness_zero]
  | succ k ih =>
      change witnessMap (k + 1) t (Semiterm.bvar (Fin.last k).succ) =
        liftWitness (k + 1) t
      rw [witnessMap_succ, Rew.q_bvar_succ, ih, liftWitness_succ]

/-- No free variable is captured or substituted by the outer witness map. -/
theorem witnessMap_fvar (t : SyntacticTerm L) (k : Nat) (x : Nat) :
    witnessMap k t (Semiterm.fvar x) = Semiterm.fvar x := by
  induction k with
  | zero => rw [witnessMap_zero, Rew.subst_fvar]
  | succ k ih => rw [witnessMap_succ, Rew.q_fvar, ih, Rew.bShift_fvar]

/-- Simultaneous bound substitution: fixed lower slots, witness in the last slot. -/
def lastSlot (k : Nat) (t : SyntacticTerm L) (i : Fin (k + 1)) :
    SyntacticSemiterm L k :=
  if h : i.val < k then Semiterm.bvar ⟨i.val, h⟩ else liftWitness k t

/-- The complete QMAP identity, for every source term and every actual witness. -/
theorem witnessMap_eq_subst (k : Nat) (t : SyntacticTerm L) :
    witnessMap k t = Rew.subst (lastSlot k t) := by
  apply Rew.ext
  · intro i
    rw [Rew.subst_bvar]
    by_cases h : i.val < k
    · rw [lastSlot, dif_pos h]
      let j : Fin k := ⟨i.val, h⟩
      have hi : i = j.castSucc := Fin.ext rfl
      exact (congrArg (fun a => witnessMap k t (Semiterm.bvar a)) hi).trans
        (witnessMap_lower t k j)
    · rw [lastSlot, dif_neg h]
      have hv : i.val = k :=
        Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h)
      have hi : i = Fin.last k := Fin.ext hv
      rw [hi]
      exact witnessMap_last t k
  · intro x
    rw [Rew.subst_fvar]
    exact witnessMap_fvar t k x

/-- The actual smaller matrix is the original matrix under this simultaneous substitution. -/
theorem liftedWitnessMatrix_eq_subst {k : Nat}
    (A : Semiproposition L (k + 1)) (t : SyntacticTerm L) :
    liftedWitnessMatrix A t = Semiformula.subst A (lastSlot k t) := by
  calc
    liftedWitnessMatrix A t = Semiformula.rewAux (witnessMap k t) A :=
      liftedWitnessMatrix_eq_rewriting A t
    _ = Semiformula.subst A (lastSlot k t) :=
      congrArg (fun rho : Rew L Nat (k + 1) Nat k => Semiformula.rewAux rho A)
        (witnessMap_eq_subst k t)

/-- Consume the actual outer witness, retaining the original matrix and its bound-slot order. -/
theorem instantiate_outerBody_eq_subst_closure {k : Nat}
    (A : Semiproposition L (k + 1)) (t : SyntacticTerm L) :
    instantiate (outerBody A) t = exsClosure (Semiformula.subst A (lastSlot k t)) :=
  (instantiate_outerBody_eq_closure A t).trans
    (congrArg (fun B : Semiproposition L k => exsClosure B)
      (liftedWitnessMatrix_eq_subst A t))

end PRA243.Herbrand
