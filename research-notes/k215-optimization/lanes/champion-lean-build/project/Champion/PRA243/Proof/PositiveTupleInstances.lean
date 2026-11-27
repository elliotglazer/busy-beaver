module

public import Champion.PRA243.Proof.IndexedTupleReading

/-!
Positive original instances of the actual negative-matrix tuple leaves.
The transformation preserves the exact source index and closed tuple.
Boolean complement and finite conjunction are proved at one unchanged
valuation of the original atoms; no Horn interpretation is assumed.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

namespace QfFormula

/-- NNF complement of a finite reading, retaining every original atom and term. -/
def neg : QfFormula L → QfFormula L
  | .verum => .falsum
  | .falsum => .verum
  | .rel r ts => .nrel r ts
  | .nrel r ts => .rel r ts
  | .and A B => .or (neg A) (neg B)
  | .or A B => .and (neg A) (neg B)

/-- This finite complement is literal negation in the original formula syntax. -/
theorem neg_toFormula (A : QfFormula L) :
    A.neg.toFormula = Semiformula.neg A.toFormula := by
  induction A with
  | verum => rfl
  | falsum => rfl
  | rel r ts => rfl
  | nrel r ts => rfl
  | and A B ihA ihB => exact congr (congrArg Semiformula.or ihA) ihB
  | or A B ihA ihB => exact congr (congrArg Semiformula.and ihA) ihB

/-- Decide the actual finite reading from the supplied Boolean atom valuation. -/
def holdsDecidable (v : AtomValuation L) (A : QfFormula L) :
    Decidable (A.holds v) :=
  match A with
  | .verum => isTrue True.intro
  | .falsum => isFalse id
  | .rel _ _ => inferInstance
  | .nrel _ _ => inferInstance
  | .and A B =>
      letI := holdsDecidable v A
      letI := holdsDecidable v B
      inferInstance
  | .or A B =>
      letI := holdsDecidable v A
      letI := holdsDecidable v B
      inferInstance
termination_by structural A

/-- Finite NNF complement has the opposite truth value at the same valuation. -/
theorem neg_holds (v : AtomValuation L) (A : QfFormula L) :
    A.neg.holds v ↔ ¬ A.holds v := by
  induction A with
  | verum => exact ⟨False.elim, fun h => h True.intro⟩
  | falsum => exact ⟨fun _ h => h, fun _ => True.intro⟩
  | rel r ts =>
      change (v _ r ts = false) ↔ ¬ (v _ r ts = true)
      cases v _ r ts <;> decide
  | nrel r ts =>
      change (v _ r ts = true) ↔ ¬ (v _ r ts = false)
      cases v _ r ts <;> decide
  | and A B ihA ihB =>
      change (A.neg.holds v ∨ B.neg.holds v) ↔ ¬ (A.holds v ∧ B.holds v)
      constructor
      · intro h hab
        exact h.elim (fun ha => ihA.mp ha hab.1) (fun hb => ihB.mp hb hab.2)
      · intro h
        letI := holdsDecidable v A
        by_cases ha : A.holds v
        · exact Or.inr (ihB.mpr (fun hb => h ⟨ha, hb⟩))
        · exact Or.inl (ihA.mpr ha)
  | or A B ihA ihB =>
      change (A.neg.holds v ∧ B.neg.holds v) ↔ ¬ (A.holds v ∨ B.holds v)
      constructor
      · intro h hab
        exact hab.elim (ihA.mp h.1) (ihB.mp h.2)
      · intro h
        exact ⟨ihA.mpr (fun ha => h (Or.inl ha)),
          ihB.mpr (fun hb => h (Or.inr hb))⟩

end QfFormula

namespace TupleLeaf

/-- A negative-matrix leaf is literally the negation of its positive original instance. -/
theorem negative_origin {j k : Nat} {A : Semisentence L k}
    (leaf : TupleLeaf L j (Semiformula.neg A)) :
    leaf.reading.toFormula =
      Semiformula.neg (Semiformula.emb (Semiformula.subst A leaf.tuple)) := by
  calc
    leaf.reading.toFormula =
        (Semiformula.emb (Semiformula.subst (Semiformula.neg A) leaf.tuple) :
          Proposition L) := leaf.provenance
    _ = Semiformula.emb (Semiformula.neg (Semiformula.subst A leaf.tuple)) :=
      congrArg (fun B : Sentence L => (Semiformula.emb B : Proposition L))
        (Semiformula.rewAux_neg (Rew.subst leaf.tuple) A)
    _ = Semiformula.neg (Semiformula.emb (Semiformula.subst A leaf.tuple)) :=
      Semiformula.rewAux_neg (Rew.emb : Rew L Empty 0 Nat 0)
        (Semiformula.subst A leaf.tuple)

/--
The positive original instance, with the same occurrence index and tuple.
Only the finite reading changes; its new provenance is proved syntactically.
-/
def positive {j k : Nat} {A : Semisentence L k}
    (leaf : TupleLeaf L j (Semiformula.neg A)) : TupleLeaf L j A := {
  sourceIndex := leaf.sourceIndex
  sourceIndex_eq := leaf.sourceIndex_eq
  tuple := leaf.tuple
  reading := leaf.reading.neg
  provenance := by
    calc
      leaf.reading.neg.toFormula = Semiformula.neg leaf.reading.toFormula :=
        QfFormula.neg_toFormula leaf.reading
      _ = Semiformula.neg
          (Semiformula.neg (Semiformula.emb (Semiformula.subst A leaf.tuple))) :=
        congrArg Semiformula.neg (negative_origin leaf)
      _ = Semiformula.emb (Semiformula.subst A leaf.tuple) :=
        Semiformula.neg_neg _
}

theorem positive_tuple {j k : Nat} {A : Semisentence L k}
    (leaf : TupleLeaf L j (Semiformula.neg A)) :
    leaf.positive.tuple = leaf.tuple := rfl

theorem positive_sourceIndex {j k : Nat} {A : Semisentence L k}
    (leaf : TupleLeaf L j (Semiformula.neg A)) :
    leaf.positive.sourceIndex = leaf.sourceIndex := rfl

theorem positive_holds {j k : Nat} {A : Semisentence L k}
    (leaf : TupleLeaf L j (Semiformula.neg A)) (v : AtomValuation L) :
    leaf.positive.reading.holds v ↔ ¬ leaf.reading.holds v :=
  QfFormula.neg_holds v leaf.reading

theorem negative_holds_iff_not_positive {j k : Nat} {A : Semisentence L k}
    (leaf : TupleLeaf L j (Semiformula.neg A)) (v : AtomValuation L) :
    leaf.reading.holds v ↔ ¬ leaf.positive.reading.holds v := by
  constructor
  · intro hn hp
    exact (positive_holds leaf v).mp hp hn
  · intro h
    letI := QfFormula.holdsDecidable v leaf.reading
    by_cases hn : leaf.reading.holds v
    · exact hn
    · exact False.elim (h ((positive_holds leaf v).mpr hn))

/-- Conjoin the corresponding positive instances in the unchanged tuple-list order. -/
def allPositive {j k : Nat} {A : Semisentence L k} (v : AtomValuation L) :
    List (TupleLeaf L j (Semiformula.neg A)) → Prop
  | [] => True
  | leaf :: tail => leaf.positive.reading.holds v ∧ allPositive v tail

/--
The negative disjunction and the conjunction of its actual positive instances
are complementary, including the empty list and repeated identical tuples.
-/
theorem listHolds_iff_not_allPositive {j k : Nat} {A : Semisentence L k}
    (v : AtomValuation L) (leaves : List (TupleLeaf L j (Semiformula.neg A))) :
    listHolds v leaves ↔ ¬ allPositive v leaves := by
  induction leaves with
  | nil => exact ⟨False.elim, fun h => h True.intro⟩
  | cons leaf tail ih =>
      change (leaf.reading.holds v ∨ listHolds v tail) ↔
        ¬ (leaf.positive.reading.holds v ∧ allPositive v tail)
      constructor
      · intro h hp
        exact h.elim
          (fun hh => (negative_holds_iff_not_positive leaf v).mp hh hp.1)
          (fun ht => ih.mp ht hp.2)
      · intro h
        letI := QfFormula.holdsDecidable v leaf.positive.reading
        by_cases hp : leaf.positive.reading.holds v
        · exact Or.inr (ih.mpr (fun ht => h ⟨hp, ht⟩))
        · exact Or.inl ((negative_holds_iff_not_positive leaf v).mpr hp)

end TupleLeaf

/--
Consume the actual accepted tuple extractor for the negative original matrix.
Every positive instance uses exactly the returned original tuple and index.
No truth oracle, lower extractor or Horn-refutation premise is supplied.
-/
theorem tupleLeaves_holds_iff_not_allPositive {k : Nat}
    (j : Nat) (A : Semisentence L k) (hA : QuantifierFree A)
    (e : Expansion L (exsClosure (Semiformula.emb (Semiformula.neg A))))
    (he : e.Ground) (v : AtomValuation L) :
    e.holds v ↔ ¬ TupleLeaf.allPositive v
      (tupleLeaves k j (Semiformula.neg A) (QuantifierFree.neg A hA) e he) :=
  (tupleLeaves_holds k j (Semiformula.neg A) (QuantifierFree.neg A hA) e he v).symm.trans
    (TupleLeaf.listHolds_iff_not_allPositive v _)

end PRA243.Herbrand
