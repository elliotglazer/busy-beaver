module

public import Champion.PRA243.Proof.ClosedTupleComposition

/-!
Finite closed tuple branches for an original universal-matrix occurrence.
Arity recursion consumes actual head expansions; finite tail recursion keeps
all stored witnesses in order. Every leaf records the unchanged occurrence,
the original matrix instance, and its actual quantifier-free reading.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- A concrete branch, indexed by its original source occurrence and matrix. -/
structure TupleLeaf (L : Language) (j : Nat) {k : Nat} (B : Semisentence L k) where
  sourceIndex : Nat
  sourceIndex_eq : sourceIndex = j
  tuple : Fin k → ClosedTerm L
  reading : QfFormula L
  provenance : reading.toFormula =
    (Semiformula.emb (Semiformula.subst B tuple) : Proposition L)

/-- At arity zero no closed term needs to be chosen. -/
theorem closed_empty_subst (B : Sentence L) :
    Semiformula.subst B (fun i : Fin 0 => Fin.elim0 i) = B := by
  change Rewriting.app (Rew.subst (fun i : Fin 0 => Fin.elim0 i)) B = B
  rw [Rew.subst_zero, ReflectiveRewriting.id_app]

namespace TupleLeaf

/-- Keep the actual matrix reading at the bottom of the witness recursion. -/
def atZero (j : Nat) (B : Sentence L) (hB : QuantifierFree B)
    (e : Expansion L (exsClosure (Semiformula.emb B))) : TupleLeaf L j B := by
  have hEmb : QuantifierFree (Semiformula.emb B : Proposition L) :=
    QuantifierFree.rewAux B (Rew.emb : Rew L Empty 0 Nat 0) hB
  exact {
    sourceIndex := j
    sourceIndex_eq := rfl
    tuple := fun i : Fin 0 => Fin.elim0 i
    reading := e.reading
    provenance := (Expansion.reading_eq_source e hEmb).trans
      (congrArg (fun C : Sentence L => (Semiformula.emb C : Proposition L))
        (closed_empty_subst B).symm)
  }

/-- Return a smaller-matrix branch to the original matrix by exact SNOC composition. -/
def snoc {k : Nat} {j : Nat} (B : Semisentence L (k + 1)) (tau : ClosedTerm L)
    (leaf : TupleLeaf L j (closedRemainingMatrix B tau)) : TupleLeaf L j B := {
  sourceIndex := leaf.sourceIndex
  sourceIndex_eq := leaf.sourceIndex_eq
  tuple := snocClosedTuple leaf.tuple tau
  reading := leaf.reading
  provenance := leaf.provenance.trans
    (congrArg (fun C : Sentence L => (Semiformula.emb C : Proposition L))
      (closedRemainingMatrix_subst B tau leaf.tuple))
}

theorem snoc_reading {k : Nat} {j : Nat}
    (B : Semisentence L (k + 1)) (tau : ClosedTerm L)
    (leaf : TupleLeaf L j (closedRemainingMatrix B tau)) :
    (snoc B tau leaf).reading = leaf.reading := rfl

theorem snoc_sourceIndex {k : Nat} {j : Nat}
    (B : Semisentence L (k + 1)) (tau : ClosedTerm L)
    (leaf : TupleLeaf L j (closedRemainingMatrix B tau)) :
    (snoc B tau leaf).sourceIndex = leaf.sourceIndex := rfl

end TupleLeaf

namespace Expansion

/-- Length of the actual outer existential witness list, used only for termination. -/
def outerLength {A : Proposition L} (e : Expansion L A) : Nat :=
  match e with
  | .exsCons _ _ tail => outerLength tail + 1
  | _ => 0
termination_by structural e

end Expansion

/--
Collect one actual existential witness list. In tupleLeaves the lower-arity
function is the result of Nat.rec itself, not an assumed extractor or proof.
-/
def collectOuterWitnesses {k : Nat} (j : Nat) (B : Semisentence L (k + 1))
    (hB : QuantifierFree B)
    (lower : (C : Semisentence L k) → QuantifierFree C →
      (e : Expansion L (exsClosure (Semiformula.emb C))) →
      Expansion.Ground e → List (TupleLeaf L j C))
    (u : Expansion L (Semiformula.exs (outerBody (Semiformula.emb B)))) :
    Expansion.Ground u → List (TupleLeaf L j B) :=
  match u with
  | .exsNil _ => fun _ => []
  | .exsCons t head tail => fun hu =>
      let ht : t.freeVariables = ∅ := hu.1
      let tau : ClosedTerm L := t.toEmpty ht
      let cleanHead := Expansion.closedWitnessHead t ht head
      let hHead : Expansion.Ground cleanHead :=
        (Expansion.closedWitnessHead_ground t ht head).mpr hu.2.1
      (lower (closedRemainingMatrix B tau)
        (closedRemainingMatrix_quantifierFree B hB tau) cleanHead hHead).map
          (TupleLeaf.snoc B tau) ++
        collectOuterWitnesses j B hB lower tail hu.2.2
termination_by Expansion.outerLength u
decreasing_by
  exact Nat.lt_succ_self _

/--
Extract the actual finite branches. The caller supplies the original occurrence
j once; every recursive head and tail retains it. No duplicate is discarded.
-/
def tupleLeaves (k : Nat) :
    (j : Nat) → (B : Semisentence L k) → QuantifierFree B →
      (e : Expansion L (exsClosure (Semiformula.emb B))) →
      Expansion.Ground e → List (TupleLeaf L j B) :=
  Nat.rec
    (motive := fun n =>
      (j : Nat) → (B : Semisentence L n) → QuantifierFree B →
        (e : Expansion L (exsClosure (Semiformula.emb B))) →
        Expansion.Ground e → List (TupleLeaf L j B))
    (fun j B hB e _ => [TupleLeaf.atZero j B hB e])
    (fun n lower j B hB e he =>
      collectOuterWitnesses j B hB (lower j)
        (Expansion.outerClosure e) ((Expansion.outerClosure_ground e).mpr he))
    k

/-- The base branch retains the actual expansion reading, including falsity. -/
theorem tupleLeaves_zero (j : Nat) (B : Sentence L) (hB : QuantifierFree B)
    (e : Expansion L (exsClosure (Semiformula.emb B))) (he : Expansion.Ground e) :
    tupleLeaves 0 j B hB e he = [TupleLeaf.atZero j B hB e] := rfl

/-- The successor uses exactly the already computed lower arity and the actual outer view. -/
theorem tupleLeaves_succ (k j : Nat) (B : Semisentence L (k + 1))
    (hB : QuantifierFree B)
    (e : Expansion L (exsClosure (Semiformula.emb B))) (he : Expansion.Ground e) :
    tupleLeaves (k + 1) j B hB e he =
      collectOuterWitnesses j B hB (tupleLeaves k j)
        (Expansion.outerClosure e) ((Expansion.outerClosure_ground e).mpr he) := rfl

end PRA243.Herbrand
