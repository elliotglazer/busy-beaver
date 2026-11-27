module

public import Champion.PRA243.Proof.ExistentialClosure

/-!
Actual one-witness substitution underneath the outer existential prefix.
This connects equality transport to Foundation's rewriting casts and
consumes the pinned qpow/exsItr theorem with its exact bound arities.
The explicit qpow composite is retained for the next last-slot proof.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Formula rewriting by an index cast is exactly ordinary type transport. -/
theorem rewAux_cast_eq_indexCast {xi : Type*} {n m : Nat}
    (h : n = m) (A : Semiformula L xi n) :
    Semiformula.rewAux (Rew.cast h) A = indexCast h A := by
  cases h
  change Rewriting.app (Rew.cast rfl) A = A
  rw [Rew.cast_eq_id, ReflectiveRewriting.id_app]

/-- Rewriting below the actual iterated prefix lifts under every unopened binder. -/
theorem rewAux_exsItr {xi zeta : Type*} {n m k : Nat}
    (rho : Rew L xi n zeta m) (A : Semiformula L xi (n + k)) :
    Semiformula.rewAux rho (exsItr (n := n) k A) =
      exsItr (n := m) k (Semiformula.rewAux (rho.qpow k) A) :=
  Rewriting.smul_exsItr (F := Semiformula L xi) (G := Semiformula L zeta) rho A

/-- Iteration at zero is actual closure after the zero-plus-arity transport. -/
theorem exsItr_zero_eq_closure {xi : Type*} (k : Nat)
    (A : Semiformula L xi (0 + k)) :
    exsItr (n := 0) k A = exsClosure (indexCast (Nat.zero_add k) A) := by
  rw [exsClosure_eq_itr k, indexCast_trans]
  rfl

/--
The matrix after one actual outer witness, with all unopened bound slots
protected by the existing qpow operation. No closedness is asserted here.
-/
def liftedWitnessMatrix {k : Nat} (A : Semiproposition L (k + 1))
    (t : SyntacticTerm L) : Semiproposition L k :=
  indexCast (Nat.zero_add k)
    (Semiformula.rewAux ((Rew.subst (fun _ : Fin 1 => t)).qpow k)
      (indexCast (Nat.add_comm k 1) A))

/-- Consuming the outer witness gives closure of that exact smaller matrix. -/
theorem instantiate_outerBody_eq_closure {k : Nat}
    (A : Semiproposition L (k + 1)) (t : SyntacticTerm L) :
    instantiate (outerBody A) t = exsClosure (liftedWitnessMatrix A t) := by
  change Semiformula.rewAux (Rew.subst (fun _ : Fin 1 => t))
      (exsItr (n := 1) k (indexCast (Nat.add_comm k 1) A)) =
    exsClosure (liftedWitnessMatrix A t)
  rw [rewAux_exsItr]
  exact exsItr_zero_eq_closure k _

/--
The smaller matrix uses precisely the source-arity cast, protected witness
substitution, and target-arity cast, in that composition order.
-/
theorem liftedWitnessMatrix_eq_rewriting {k : Nat}
    (A : Semiproposition L (k + 1)) (t : SyntacticTerm L) :
    liftedWitnessMatrix A t =
      Semiformula.rewAux
        ((Rew.cast (Nat.zero_add k)).comp
          (((Rew.subst (fun _ : Fin 1 => t)).qpow k).comp
            (Rew.cast (Nat.add_comm k 1)))) A := by
  unfold liftedWitnessMatrix
  rw [← rewAux_cast_eq_indexCast (Nat.zero_add k),
    ← rewAux_cast_eq_indexCast (Nat.add_comm k 1)]
  symm
  exact
    (TransitiveRewriting.comp_app
      (((Rew.subst (fun _ : Fin 1 => t)).qpow k).comp
        (Rew.cast (Nat.add_comm k 1)))
      (Rew.cast (Nat.zero_add k)) A).trans
      (congrArg (Semiformula.rewAux (Rew.cast (Nat.zero_add k)))
        (TransitiveRewriting.comp_app (Rew.cast (Nat.add_comm k 1))
          ((Rew.subst (fun _ : Fin 1 => t)).qpow k) A))

end PRA243.Herbrand
