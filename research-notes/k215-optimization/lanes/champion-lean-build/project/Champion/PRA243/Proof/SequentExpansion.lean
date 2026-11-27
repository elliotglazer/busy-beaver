module

public import Champion.PRA243.Proof.TraversalAlignment
public import Champion.PRA243.Proof.FragmentSubstitution
public import Champion.PRA243.Proof.LocalExpansionRules
public import Foundation.FirstOrder.LK.Basic

/-!
The data returned by finite LK extraction, and four literal constructor cases.
An input package is the actual recursive output for a premise. Its validity
is stored with its constructed context; no global extraction theorem is assumed.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- A finite valid expansion of precisely the supplied multiset sequent. -/
structure SequentExpansion (L : Language) (Gamma : LK.Sequent L) where
  traversal : Multiset.Traversal Gamma
  context : ContextExpansion L traversal.toList
  valid : context.valid

/-- The expansion witness convention agrees with LK's one-entry substitution. -/
theorem instantiate_eq_lk (A : Semiproposition L 1) (t : SyntacticTerm L) :
    instantiate A t = A/[t] := by
  change Semiformula.subst A (fun _ : Fin 1 => t) = Semiformula.subst A ![t]
  apply congrArg (Semiformula.subst A)
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

namespace SequentExpansion

/-- The two copies of the same atom give the literal identity-rule expansion. -/
def identity {k : Nat} (r : L.Rel k) (ts : Fin k → SyntacticTerm L) :
    SequentExpansion L
      (Multiset.atom (Semiformula.rel r ts) + Multiset.atom (Semiformula.nrel r ts)) where
  traversal := (Multiset.Traversal.atom (Semiformula.rel r ts)).succ (Semiformula.nrel r ts)
  context := .cons (.nrel r ts) (.cons (.rel r ts) .nil)
  valid := by
    intro v
    change v k r ts = false ∨ v k r ts = true ∨ False
    cases h : v k r ts <;> simp [h]

/-- The literal verum axiom has its singleton true expansion. -/
def verum : SequentExpansion L (Multiset.atom (Semiformula.verum : Proposition L)) where
  traversal := Multiset.Traversal.atom Semiformula.verum
  context := .cons .verum .nil
  valid := by
    intro v
    exact Or.inl True.intro

/-- Weakening adds a default expansion of the exact new formula occurrence. -/
def weaken {Gamma : LK.Sequent L} (premise : SequentExpansion L Gamma)
    (A : Proposition L) (hA : ExistentialOnly L A) :
    SequentExpansion L (Gamma + Multiset.atom A) where
  traversal := premise.traversal.succ A
  context := ContextExpansion.weaken premise.context A hA
  valid := ContextExpansion.valid_weaken premise.context A hA premise.valid

/--
The literal LK existential rule records its actual term, after aligning the
premise's instance occurrence. All other occurrences and witnesses are retained.
-/
def existsRule [L.DecidableEq] {Gamma : LK.Sequent L} {A : Semiproposition L 1}
    (t : SyntacticTerm L) (hA : ExistentialOnly L A)
    (premise : SequentExpansion L (Gamma + Multiset.atom (A/[t]))) :
    SequentExpansion L (Gamma + Multiset.atom (Semiformula.exs A)) := by
  let side : Multiset.Traversal Gamma := premise.traversal.remove (a := A/[t])
  have hindex :
      (premise.traversal.toList : Multiset (Proposition L)) =
        Gamma + Multiset.atom (instantiate A t) := by
    simpa only [instantiate_eq_lk] using premise.traversal.coe_toList
  let ordered := ContextExpansion.alignToTraversal
    (side.succ (instantiate A t)) hindex premise.context
  have hordered : ordered.valid :=
    (ContextExpansion.alignToTraversal_valid
      (side.succ (instantiate A t)) hindex premise.context).mpr premise.valid
  exact {
    traversal := side.succ (Semiformula.exs A)
    context := ContextExpansion.existsHead hA t ordered
    valid := ContextExpansion.existsHead_valid hA t ordered hordered }

end SequentExpansion
end PRA243.Herbrand
