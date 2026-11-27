module

public import Champion.PRA243.Proof.IndexedTupleLeaves

/-!
Valuation correctness of the actual original-occurrence tuple list. Every
quantifier-free leaf is evaluated at the same original atom valuation.
The lower-arity hypothesis in the collector lemma is discharged by Nat
induction in the final unconditional tupleLeaves_holds theorem.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

namespace TupleLeaf

/-- Read the actual finite list as a disjunction, with the empty list false. -/
def listHolds {j k : Nat} {B : Semisentence L k} (v : AtomValuation L) :
    List (TupleLeaf L j B) → Prop
  | [] => False
  | leaf :: tail => leaf.reading.holds v ∨ listHolds v tail

theorem listHolds_append {j k : Nat} {B : Semisentence L k}
    (v : AtomValuation L) (xs ys : List (TupleLeaf L j B)) :
    listHolds v (xs ++ ys) ↔ listHolds v xs ∨ listHolds v ys := by
  induction xs with
  | nil =>
      change listHolds v ys ↔ False ∨ listHolds v ys
      exact ⟨Or.inr, fun h => h.elim False.elim id⟩
  | cons leaf xs ih =>
      change (leaf.reading.holds v ∨ listHolds v (xs ++ ys)) ↔
        ((leaf.reading.holds v ∨ listHolds v xs) ∨ listHolds v ys)
      constructor
      · intro h
        rcases h with hh | ht
        · exact Or.inl (Or.inl hh)
        · rcases ih.mp ht with hx | hy
          · exact Or.inl (Or.inr hx)
          · exact Or.inr hy
      · intro h
        rcases h with (hh | hx) | hy
        · exact Or.inl hh
        · exact Or.inr (ih.mpr (Or.inl hx))
        · exact Or.inr (ih.mpr (Or.inr hy))

/-- Appending a witness to a tuple preserves every stored leaf reading. -/
theorem listHolds_snoc {j k : Nat} (B : Semisentence L (k + 1))
    (tau : ClosedTerm L) (v : AtomValuation L)
    (xs : List (TupleLeaf L j (closedRemainingMatrix B tau))) :
    listHolds v (xs.map (TupleLeaf.snoc B tau)) ↔ listHolds v xs := by
  induction xs with
  | nil => rfl
  | cons leaf tail ih => exact or_congr Iff.rfl ih

end TupleLeaf

/--
The collector preserves reading truth whenever its actual lower-arity
recursive result does. The final theorem below supplies this by induction.
-/
theorem collectOuterWitnesses_holds {k : Nat}
    (j : Nat) (B : Semisentence L (k + 1)) (hB : QuantifierFree B)
    (lower : (C : Semisentence L k) → QuantifierFree C →
      (e : Expansion L (exsClosure (Semiformula.emb C))) →
      Expansion.Ground e → List (TupleLeaf L j C))
    (v : AtomValuation L)
    (hlower : ∀ (C : Semisentence L k) (hC : QuantifierFree C)
      (e : Expansion L (exsClosure (Semiformula.emb C))) (he : Expansion.Ground e),
      TupleLeaf.listHolds v (lower C hC e he) ↔ e.holds v)
    (u : Expansion L (Semiformula.exs (outerBody (Semiformula.emb B))))
    (hu : Expansion.Ground u) :
    TupleLeaf.listHolds v (collectOuterWitnesses j B hB lower u hu) ↔ u.holds v :=
  match u, hu with
  | .exsNil body, hu => by
      conv =>
        lhs
        rw [collectOuterWitnesses.eq_def]
      rfl
  | .exsCons t head tail, hu => by
      let ht : t.freeVariables = ∅ := hu.1
      let tau : ClosedTerm L := t.toEmpty ht
      let cleanHead := Expansion.closedWitnessHead t ht head
      let hHead : Expansion.Ground cleanHead :=
        (Expansion.closedWitnessHead_ground t ht head).mpr hu.2.1
      let xs := lower (closedRemainingMatrix B tau)
        (closedRemainingMatrix_quantifierFree B hB tau) cleanHead hHead
      have hh : TupleLeaf.listHolds v xs ↔ head.holds v :=
        (hlower (closedRemainingMatrix B tau)
          (closedRemainingMatrix_quantifierFree B hB tau) cleanHead hHead).trans (by
            change (Expansion.closedWitnessHead t ht head).reading.holds v ↔
              head.reading.holds v
            rw [Expansion.closedWitnessHead_reading])
      have htails :
          TupleLeaf.listHolds v (collectOuterWitnesses j B hB lower tail hu.2.2) ↔
            tail.holds v :=
        collectOuterWitnesses_holds j B hB lower v hlower tail hu.2.2
      calc
        TupleLeaf.listHolds v
            (collectOuterWitnesses j B hB lower (.exsCons t head tail) hu) ↔
            TupleLeaf.listHolds v
              (xs.map (TupleLeaf.snoc B tau) ++
                collectOuterWitnesses j B hB lower tail hu.2.2) := by
          conv =>
            lhs
            rw [collectOuterWitnesses.eq_def]
          rfl
        _ ↔ TupleLeaf.listHolds v (xs.map (TupleLeaf.snoc B tau)) ∨
            TupleLeaf.listHolds v (collectOuterWitnesses j B hB lower tail hu.2.2) :=
          TupleLeaf.listHolds_append v _ _
        _ ↔ TupleLeaf.listHolds v xs ∨ tail.holds v :=
          or_congr (TupleLeaf.listHolds_snoc B tau v xs) htails
        _ ↔ head.holds v ∨ tail.holds v := or_congr hh Iff.rfl
        _ ↔ (Expansion.exsCons t head tail).holds v := Iff.rfl
termination_by Expansion.outerLength u
decreasing_by
  exact Nat.lt_succ_self _

/--
For every original occurrence and matrix, the actual finite tuple list has
exactly the same truth value as the supplied grounded expansion. No lower
extractor, correctness promise, new valuation or semantic model is assumed.
-/
theorem tupleLeaves_holds (k : Nat) :
    ∀ (j : Nat) (B : Semisentence L k) (hB : QuantifierFree B)
      (e : Expansion L (exsClosure (Semiformula.emb B))) (he : Expansion.Ground e)
      (v : AtomValuation L),
      TupleLeaf.listHolds v (tupleLeaves k j B hB e he) ↔ e.holds v := by
  induction k with
  | zero =>
      intro j B hB e he v
      rw [tupleLeaves_zero]
      change (e.holds v ∨ False) ↔ e.holds v
      exact ⟨fun h => h.elim id False.elim, Or.inl⟩
  | succ k ih =>
      intro j B hB e he v
      rw [tupleLeaves_succ]
      exact
        (collectOuterWitnesses_holds j B hB (tupleLeaves k j) v
          (fun C hC head hHead => ih j C hC head hHead v)
          (Expansion.outerClosure e) ((Expansion.outerClosure_ground e).mpr he)).trans
          (by
            change (Expansion.outerClosure e).reading.holds v ↔ e.reading.holds v
            rw [Expansion.outerClosure_reading])

end PRA243.Herbrand
