module

public import Champion.PRA243.Proof.LastSlotSubstitution

/-!
Recover the closed term already represented by a grounded witness and keep
the original closed matrix through one actual existential-instance step.
The final operation transports the existing head expansion; it does not
choose or construct a different witness or proof branch.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Lift a closed witness into the remaining original bound-variable context. -/
def closedLiftWitness (k : Nat) (tau : ClosedTerm L) : ClosedSemiterm L k :=
  Rew.empty tau

/-- Closed lifting and embedding give exactly the previously checked witness lift. -/
theorem emb_closedLiftWitness (k : Nat) (tau : ClosedTerm L) :
    (Rew.emb (closedLiftWitness k tau) : SyntacticSemiterm L k) =
      liftWitness k (Rew.emb tau) := by
  have h :
      (Rew.emb : Rew L Empty k Nat k).comp
        (Rew.empty : Rew L Empty 0 Empty k) =
      (Rew.map Fin.elim0 id : Rew L Nat 0 Nat k).comp
        (Rew.emb : Rew L Empty 0 Nat 0) := by
    apply Rew.ext
    · intro i
      exact Fin.elim0 i
    · intro x
      exact Empty.elim x
  exact Rew.ext' h tau

/-- The closed form of the original matrix's last-slot substitution. -/
def closedLastSlot (k : Nat) (tau : ClosedTerm L) (i : Fin (k + 1)) :
    ClosedSemiterm L k :=
  if h : i.val < k then Semiterm.bvar ⟨i.val, h⟩ else closedLiftWitness k tau

/-- Embedding the complete closed vector recovers the actual syntactic witness vector. -/
theorem emb_closedLastSlot (k : Nat) (tau : ClosedTerm L) :
    (fun i : Fin (k + 1) =>
      (Rew.emb (closedLastSlot k tau i) : SyntacticSemiterm L k)) =
    lastSlot k (Rew.emb tau) := by
  funext i
  by_cases h : i.val < k
  · simp only [closedLastSlot, lastSlot, dif_pos h, Rew.emb_bvar]
  · simp only [closedLastSlot, lastSlot, dif_neg h, emb_closedLiftWitness]

/-- Substitute the recovered closed term into the last slot of the original matrix. -/
def closedRemainingMatrix {k : Nat} (B : Semisentence L (k + 1))
    (tau : ClosedTerm L) : Semisentence L k :=
  Semiformula.subst B (closedLastSlot k tau)

/-- This is the actual original-matrix instance, before and after free-variable embedding. -/
theorem emb_closedRemainingMatrix {k : Nat}
    (B : Semisentence L (k + 1)) (tau : ClosedTerm L) :
    (Semiformula.emb (closedRemainingMatrix B tau) : Semiproposition L k) =
      Semiformula.subst (Semiformula.emb B) (lastSlot k (Rew.emb tau)) := by
  calc
    (Semiformula.emb (closedRemainingMatrix B tau) : Semiproposition L k) =
        Semiformula.subst (Semiformula.emb B)
          (fun i => Rew.emb (closedLastSlot k tau i)) :=
      Semiformula.coe_subst_eq_subst_coe B (closedLastSlot k tau)
    _ = Semiformula.subst (Semiformula.emb B) (lastSlot k (Rew.emb tau)) :=
      congrArg
        (fun v : Fin (k + 1) → SyntacticSemiterm L k =>
          Semiformula.subst (Semiformula.emb B) v)
        (emb_closedLastSlot k tau)

/--
Groundness recovers the exact stored witness as a closed term. The resulting
head formula is closure of the original closed matrix with that term in its
last slot, not merely an interpreted or equivalent formula.
-/
theorem instantiate_outerBody_eq_closed {k : Nat}
    (B : Semisentence L (k + 1)) (t : SyntacticTerm L)
    (ht : t.freeVariables = ∅) :
    instantiate (outerBody (Semiformula.emb B)) t =
      exsClosure (Semiformula.emb (closedRemainingMatrix B (t.toEmpty ht))) := by
  have hmatrix :
      (Semiformula.emb (closedRemainingMatrix B (t.toEmpty ht)) : Semiproposition L k) =
        Semiformula.subst (Semiformula.emb B) (lastSlot k t) := by
    simpa only [Semiterm.emb_toEmpty] using
      emb_closedRemainingMatrix B (t.toEmpty ht)
  exact (instantiate_outerBody_eq_subst_closure (Semiformula.emb B) t).trans
    (congrArg (fun A : Semiproposition L k => exsClosure A) hmatrix.symm)

namespace Expansion

/-- Retain the actual head expansion under the exact closed original-matrix index. -/
def closedWitnessHead {k : Nat} {B : Semisentence L (k + 1)}
    (t : SyntacticTerm L) (ht : t.freeVariables = ∅)
    (head : Expansion L (instantiate (outerBody (Semiformula.emb B)) t)) :
    Expansion L
      (exsClosure (Semiformula.emb (closedRemainingMatrix B (t.toEmpty ht)))) :=
  cast (instantiate_outerBody_eq_closed B t ht) head

/-- Closing the stored witness preserves every reading in its actual head branch. -/
theorem closedWitnessHead_reading {k : Nat} {B : Semisentence L (k + 1)}
    (t : SyntacticTerm L) (ht : t.freeVariables = ∅)
    (head : Expansion L (instantiate (outerBody (Semiformula.emb B)) t)) :
    (closedWitnessHead t ht head).reading = head.reading :=
  cast_reading (instantiate_outerBody_eq_closed B t ht) head

/-- All original head witnesses and atom terms remain grounded after the index transport. -/
theorem closedWitnessHead_ground {k : Nat} {B : Semisentence L (k + 1)}
    (t : SyntacticTerm L) (ht : t.freeVariables = ∅)
    (head : Expansion L (instantiate (outerBody (Semiformula.emb B)) t)) :
    Ground (closedWitnessHead t ht head) ↔ Ground head :=
  ground_cast (instantiate_outerBody_eq_closed B t ht) head

end Expansion
end PRA243.Herbrand
