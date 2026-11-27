module

public import Champion.PRA243.Proof.OccurrenceAlignment
public import Foundation.Vorspiel.Multiset

/-!
Align a supplied finite expansion context with an explicit traversal of the
same multiset. The multiset equality is used only to prove a list permutation;
all output data are supplied by the existing occurrence-alignment operation.
-/

@[expose] public section

namespace PRA243.Herbrand.ContextExpansion

open FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

/-- Align all occurrences with a supplied traversal of their exact multiset. -/
def alignToTraversal {Gamma : Multiset (Proposition L)}
    (target : Multiset.Traversal Gamma) {xs : List (Proposition L)}
    (h : (xs : Multiset (Proposition L)) = Gamma)
    (e : ContextExpansion L xs) : ContextExpansion L target.toList :=
  align target.toList e
    (Multiset.coe_eq_coe.mp (h.trans target.coe_toList.symm))

/-- Traversal alignment preserves the reading at each atomic valuation. -/
theorem alignToTraversal_holds {Gamma : Multiset (Proposition L)}
    (target : Multiset.Traversal Gamma) {xs : List (Proposition L)}
    (h : (xs : Multiset (Proposition L)) = Gamma)
    (e : ContextExpansion L xs) (v : AtomValuation L) :
    (alignToTraversal target h e).holds v ↔ e.holds v := by
  exact align_holds target.toList e
    (Multiset.coe_eq_coe.mp (h.trans target.coe_toList.symm)) v

/-- Traversal alignment preserves validity in both directions. -/
theorem alignToTraversal_valid {Gamma : Multiset (Proposition L)}
    (target : Multiset.Traversal Gamma) {xs : List (Proposition L)}
    (h : (xs : Multiset (Proposition L)) = Gamma)
    (e : ContextExpansion L xs) :
    (alignToTraversal target h e).valid ↔ e.valid := by
  exact align_valid target.toList e
    (Multiset.coe_eq_coe.mp (h.trans target.coe_toList.symm))

end PRA243.Herbrand.ContextExpansion
