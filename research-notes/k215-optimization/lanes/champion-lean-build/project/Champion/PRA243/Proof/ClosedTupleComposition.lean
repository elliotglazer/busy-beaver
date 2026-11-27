module

public import Champion.PRA243.Proof.ClosedWitnessInstance
public import Champion.PRA243.Proof.QfRigidity

/-!
Compose the exact closed last-slot instance with a closed tuple for the
remaining original slots. The recovered outer witness is appended, so the
original bound-variable order and the original matrix are retained.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Append the recovered outer witness in the final original bound slot. -/
def snocClosedTuple {k : Nat} (sigma : Fin k → ClosedTerm L) (tau : ClosedTerm L)
    (i : Fin (k + 1)) : ClosedTerm L :=
  if h : i.val < k then sigma ⟨i.val, h⟩ else tau

theorem snocClosedTuple_lower {k : Nat}
    (sigma : Fin k → ClosedTerm L) (tau : ClosedTerm L) (i : Fin k) :
    snocClosedTuple sigma tau i.castSucc = sigma i := by
  change (if h : i.val < k then sigma ⟨i.val, h⟩ else tau) = sigma i
  rw [dif_pos i.isLt]

theorem snocClosedTuple_last {k : Nat}
    (sigma : Fin k → ClosedTerm L) (tau : ClosedTerm L) :
    snocClosedTuple sigma tau (Fin.last k) = tau := by
  change (if h : k < k then sigma ⟨k, h⟩ else tau) = tau
  rw [dif_neg (Nat.lt_irrefl k)]

/-- Any subsequent closed substitution leaves the lifted closed witness unchanged. -/
theorem subst_closedLiftWitness {k : Nat}
    (sigma : Fin k → ClosedTerm L) (tau : ClosedTerm L) :
    Rew.subst sigma (closedLiftWitness k tau) = tau := by
  have h :
      (Rew.subst sigma).comp (Rew.empty : Rew L Empty 0 Empty k) =
        (Rew.id : Rew L Empty 0 Empty 0) := by
    apply Rew.ext
    · intro i
      exact Fin.elim0 i
    · intro x
      exact Empty.elim x
  exact (Rew.ext' h tau).trans (Rew.id_app tau)

/-- The complete composed substitution vector is the original tuple with its last entry appended. -/
theorem subst_closedLastSlot {k : Nat}
    (sigma : Fin k → ClosedTerm L) (tau : ClosedTerm L) :
    (fun i : Fin (k + 1) => Rew.subst sigma (closedLastSlot k tau i)) =
      snocClosedTuple sigma tau := by
  funext i
  by_cases h : i.val < k
  · simp only [closedLastSlot, snocClosedTuple, dif_pos h, Rew.subst_bvar]
  · simp only [closedLastSlot, snocClosedTuple, dif_neg h, subst_closedLiftWitness]

/--
Substituting the remaining closed tuple after one witness step is exactly
one simultaneous substitution into the original closed matrix.
-/
theorem closedRemainingMatrix_subst {k : Nat}
    (B : Semisentence L (k + 1)) (tau : ClosedTerm L)
    (sigma : Fin k → ClosedTerm L) :
    Semiformula.subst (closedRemainingMatrix B tau) sigma =
      Semiformula.subst B (snocClosedTuple sigma tau) := by
  calc
    Semiformula.subst (closedRemainingMatrix B tau) sigma =
        Semiformula.rewAux
          ((Rew.subst sigma).comp (Rew.subst (closedLastSlot k tau))) B :=
      (TransitiveRewriting.comp_app (Rew.subst (closedLastSlot k tau))
        (Rew.subst sigma) B).symm
    _ = Semiformula.subst B
        (fun i => Rew.subst sigma (closedLastSlot k tau i)) :=
      congrArg
        (fun rho : Rew L Empty (k + 1) Empty 0 => Semiformula.rewAux rho B)
        (Rew.subst_comp_subst (closedLastSlot k tau) sigma)
    _ = Semiformula.subst B (snocClosedTuple sigma tau) :=
      congrArg (fun v : Fin (k + 1) → ClosedTerm L => Semiformula.subst B v)
        (subst_closedLastSlot sigma tau)

/-- The actual smaller original matrix retains the literal quantifier-free grammar. -/
theorem closedRemainingMatrix_quantifierFree {k : Nat}
    (B : Semisentence L (k + 1)) (h : QuantifierFree B) (tau : ClosedTerm L) :
    QuantifierFree (closedRemainingMatrix B tau) :=
  QuantifierFree.rewAux B (Rew.subst (closedLastSlot k tau)) h

/-- Every final closed tuple instance remains in the literal quantifier-free grammar. -/
theorem closedTupleInstance_quantifierFree {k : Nat}
    (B : Semisentence L k) (h : QuantifierFree B)
    (sigma : Fin k → ClosedTerm L) :
    QuantifierFree (Semiformula.subst B sigma) :=
  QuantifierFree.rewAux B (Rew.subst sigma) h

end PRA243.Herbrand
