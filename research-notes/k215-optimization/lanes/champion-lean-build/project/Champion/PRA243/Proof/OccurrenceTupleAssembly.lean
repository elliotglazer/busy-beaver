module

public import Champion.PRA243.Proof.IndexedTupleReading
public import Champion.PRA243.Proof.ClosedSourceIndices

/-!
Assemble the actual finite tuple lists at original source-list positions.
Alignment precedes grounding, so the existing checked permutation operation
preserves every duplicate source occurrence. The separate sequent falsum
entry contributes no tuple; an arity-zero falsum matrix remains a matrix.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- A quantifier-free matrix is in the exact existential-only fragment. -/
theorem QuantifierFree.existentialOnly {n : Nat} (A : Semiproposition L n) :
    QuantifierFree A → ExistentialOnly L A := by
  induction A with
  | verum => exact fun _ => .verum
  | falsum => exact fun _ => .falsum
  | rel r ts => exact fun _ => .rel r ts
  | nrel r ts => exact fun _ => .nrel r ts
  | and A B ihA ihB => exact fun h => .and (ihA h.1) (ihB h.2)
  | or A B ihA ihB => exact fun h => .or (ihA h.1) (ihB h.2)
  | all A ih => exact fun h => False.elim h
  | exs A ih => exact fun h => False.elim h

/-- Closing all remaining bound slots introduces only existential quantifiers. -/
theorem existentialOnly_exsClosure (n : Nat) :
    ∀ (A : Semiproposition L n), ExistentialOnly L A →
      ExistentialOnly L (exsClosure A) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun A h => ih (Semiformula.exs A) (.exs h)

/-- Existential closure changes bound slots and preserves the free-variable set. -/
theorem exsClosure_freeVariables (n : Nat) :
    ∀ (A : Semiproposition L n), (exsClosure A).freeVariables = A.freeVariables := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
      intro A
      exact (ih (Semiformula.exs A)).trans (Semiformula.freeVariables_exs A)

/-- The exact original closed matrix, with its literal arity and QF syntax. -/
structure ClosedSourceMatrix (L : Language) : Type _ where
  arity : Nat
  matrix : Semisentence L arity
  quantifierFree : QuantifierFree matrix

namespace ClosedSourceMatrix

def formula (m : ClosedSourceMatrix L) : Proposition L :=
  exsClosure (Semiformula.emb m.matrix)

theorem formula_fragment (m : ClosedSourceMatrix L) :
    ExistentialOnly L m.formula :=
  existentialOnly_exsClosure m.arity (Semiformula.emb m.matrix)
    (QuantifierFree.existentialOnly (Semiformula.emb m.matrix)
      (QuantifierFree.rewAux m.matrix Rew.emb m.quantifierFree))

theorem formula_closed (m : ClosedSourceMatrix L) :
    m.formula.freeVariables = ∅ :=
  (exsClosure_freeVariables m.arity (Semiformula.emb m.matrix)).trans
    (Semiformula.freeVariables_emb m.matrix)

end ClosedSourceMatrix

/--
A source-list occurrence is either an original matrix or the separate falsum
conclusion of a refutation sequent. No two equal occurrences are identified.
-/
inductive SourceOccurrence (L : Language) : Type _
  | matrix (m : ClosedSourceMatrix L)
  | falsum

namespace SourceOccurrence

def formula : SourceOccurrence L → Proposition L
  | .matrix m => m.formula
  | .falsum => .falsum

theorem formula_fragment (s : SourceOccurrence L) : ExistentialOnly L s.formula := by
  cases s with
  | matrix m => exact m.formula_fragment
  | falsum => exact .falsum

theorem formula_closed (s : SourceOccurrence L) : s.formula.freeVariables = ∅ := by
  cases s with
  | matrix m => exact m.formula_closed
  | falsum => rfl

end SourceOccurrence

/--
A finite list of finite tuple lists, indexed by the original ordered sources.
At position j, each stored TupleLeaf has that exact source index and matrix.
The falsum constructor retains its position but has no tuple list.
-/
inductive OccurrenceTupleFamily (L : Language) :
    Nat → List (SourceOccurrence L) → Type _
  | nil (j : Nat) : OccurrenceTupleFamily L j []
  | matrix {j : Nat} {sources : List (SourceOccurrence L)}
      (m : ClosedSourceMatrix L)
      (leaves : List (TupleLeaf L j m.matrix))
      (tail : OccurrenceTupleFamily L (j + 1) sources) :
      OccurrenceTupleFamily L j (.matrix m :: sources)
  | falsum {j : Nat} {sources : List (SourceOccurrence L)}
      (tail : OccurrenceTupleFamily L (j + 1) sources) :
      OccurrenceTupleFamily L j (.falsum :: sources)

namespace OccurrenceTupleFamily

/-- Disjoin the actual per-occurrence tuple lists, retaining their list order. -/
def holds (v : AtomValuation L) {j : Nat} {sources : List (SourceOccurrence L)}
    (family : OccurrenceTupleFamily L j sources) : Prop :=
  match family with
  | .nil _ => False
  | .matrix _ leaves tail => TupleLeaf.listHolds v leaves ∨ tail.holds v
  | .falsum tail => tail.holds v

def valid {j : Nat} {sources : List (SourceOccurrence L)}
    (family : OccurrenceTupleFamily L j sources) : Prop :=
  ∀ v : AtomValuation L, family.holds v

end OccurrenceTupleFamily

/-- Collect from each actual expansion in the original ordered context. -/
def collectOccurrenceFamily (j : Nat) (sources : List (SourceOccurrence L))
    (e : ContextExpansion L (sources.map SourceOccurrence.formula)) :
    e.Ground → OccurrenceTupleFamily L j sources :=
  match sources, e with
  | [], .nil => fun _ => .nil j
  | .matrix m :: rest, .cons head tail => fun he =>
      .matrix m (tupleLeaves m.arity j m.matrix m.quantifierFree head he.1)
        (collectOccurrenceFamily (j + 1) rest tail he.2)
  | .falsum :: rest, .cons _ tail => fun he =>
      .falsum (collectOccurrenceFamily (j + 1) rest tail he.2)
termination_by structural sources

/--
All original matrix readings are evaluated at the same atom valuation. The
separate falsum contributes False, while a falsum matrix is collected normally.
-/
theorem collectOccurrenceFamily_holds (j : Nat)
    (sources : List (SourceOccurrence L))
    (e : ContextExpansion L (sources.map SourceOccurrence.formula))
    (he : e.Ground) (v : AtomValuation L) :
    (collectOccurrenceFamily j sources e he).holds v ↔ e.holds v :=
  match sources, e, he with
  | [], .nil, _ => Iff.rfl
  | .matrix m :: rest, .cons head tail, he =>
      or_congr (tupleLeaves_holds m.arity j m.matrix m.quantifierFree head he.1 v)
        (collectOccurrenceFamily_holds (j + 1) rest tail he.2 v)
  | .falsum :: rest, .cons .falsum tail, he =>
      (collectOccurrenceFamily_holds (j + 1) rest tail he.2 v).trans
        ⟨Or.inr, fun h => h.elim False.elim id⟩
termination_by structural sources

theorem collectOccurrenceFamily_valid (j : Nat)
    (sources : List (SourceOccurrence L))
    (e : ContextExpansion L (sources.map SourceOccurrence.formula))
    (he : e.Ground) (hv : e.valid) :
    (collectOccurrenceFamily j sources e he).valid := by
  intro v
  exact (collectOccurrenceFamily_holds j sources e he v).mpr (hv v)

/--
Consume the actual cut-free LK extraction. The only list interface is exact
equality with the input sequent as a multiset. Fragment membership, closedness,
alignment validity, grounding and the tuple-family validity are all derived.
The returned family retains the supplied source order, including duplicates.
-/
def extractedOccurrenceTuples [L.DecidableEq] (zero : ClosedTerm L)
    (sources : List (SourceOccurrence L)) {Gamma : LK.Sequent L}
    (d : LK.Derivation Gamma) (hcut : d.IsCutFree)
    (hGamma : (sources.map SourceOccurrence.formula :
      Multiset (Proposition L)) = Gamma) :
    {family : OccurrenceTupleFamily L 0 sources // family.valid} := by
  have hfrag : SequentFragment Gamma := by
    intro A hA
    rw [← hGamma] at hA
    have hm : A ∈ sources.map SourceOccurrence.formula := Multiset.mem_coe.mp hA
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    rw [← hs]
    exact s.formula_fragment
  let original := extract d hcut hfrag
  have p : original.traversal.toList.Perm (sources.map SourceOccurrence.formula) :=
    Multiset.coe_eq_coe.mp (original.traversal.coe_toList.trans hGamma.symm)
  let aligned := ContextExpansion.align
    (sources.map SourceOccurrence.formula) original.context p
  have haligned : aligned.valid :=
    (ContextExpansion.align_valid (sources.map SourceOccurrence.formula)
      original.context p).mpr original.valid
  have hclosed : ∀ A ∈ sources.map SourceOccurrence.formula, A.freeVariables = ∅ := by
    intro A hA
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hA
    rw [← hs]
    exact s.formula_closed
  let grounded := ContextExpansion.groundClosed zero aligned hclosed
  have hground : grounded.Ground :=
    ContextExpansion.groundClosed_ground zero aligned hclosed
  have hvalid : grounded.valid :=
    ContextExpansion.groundClosed_valid zero aligned hclosed haligned
  exact ⟨collectOccurrenceFamily 0 sources grounded hground,
    collectOccurrenceFamily_valid 0 sources grounded hground hvalid⟩

end PRA243.Herbrand
