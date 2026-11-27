module

public import Champion.PRA243.Proof.SequentExpansion

/-!
The three remaining propositional cases of finite LK extraction. Each rule
constructs its conclusion from the actual premise packages. Alignment retains
all occurrences; contraction and conjunction merge the required witness data.
-/

@[expose] public section

namespace PRA243.Herbrand.SequentExpansion

open FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

/-- Contract two occurrences by merging their expansions, leaving the side context intact. -/
def contractRule {Gamma : LK.Sequent L} {A : Proposition L}
    (premise : SequentExpansion L (Gamma + (Multiset.atom A + Multiset.atom A))) :
    SequentExpansion L (Gamma + Multiset.atom A) := by
  let twice : Multiset.Traversal ((Gamma + Multiset.atom A) + Multiset.atom A) :=
    premise.traversal.cast (add_assoc Gamma (Multiset.atom A) (Multiset.atom A)).symm
  let side : Multiset.Traversal Gamma := (twice.remove (a := A)).remove (a := A)
  have hindex :
      (premise.traversal.toList : Multiset (Proposition L)) =
        (Gamma + Multiset.atom A) + Multiset.atom A :=
    premise.traversal.coe_toList.trans
      (add_assoc Gamma (Multiset.atom A) (Multiset.atom A)).symm
  let ordered := ContextExpansion.alignToTraversal
    ((side.succ A).succ A) hindex premise.context
  have hordered : ordered.valid :=
    (ContextExpansion.alignToTraversal_valid
      ((side.succ A).succ A) hindex premise.context).mpr premise.valid
  exact {
    traversal := side.succ A
    context := ContextExpansion.contractHead ordered
    valid := fun v => ContextExpansion.contractHead_holds ordered v (hordered v) }

/-- Disjunction combines precisely its two principal occurrences. -/
def orRule {Gamma : LK.Sequent L} {A B : Proposition L}
    (premise : SequentExpansion L (Gamma + (Multiset.atom A + Multiset.atom B))) :
    SequentExpansion L (Gamma + Multiset.atom (Semiformula.or A B)) := by
  let twice : Multiset.Traversal ((Gamma + Multiset.atom A) + Multiset.atom B) :=
    premise.traversal.cast (add_assoc Gamma (Multiset.atom A) (Multiset.atom B)).symm
  let side : Multiset.Traversal Gamma := (twice.remove (a := B)).remove (a := A)
  have hswap : Gamma + (Multiset.atom A + Multiset.atom B) =
      (Gamma + Multiset.atom B) + Multiset.atom A := by
    exact (congrArg (fun t => Gamma + t)
      (add_comm (Multiset.atom A) (Multiset.atom B))).trans
      (add_assoc Gamma (Multiset.atom B) (Multiset.atom A)).symm
  have hindex :
      (premise.traversal.toList : Multiset (Proposition L)) =
        (Gamma + Multiset.atom B) + Multiset.atom A :=
    premise.traversal.coe_toList.trans hswap
  let ordered := ContextExpansion.alignToTraversal
    ((side.succ B).succ A) hindex premise.context
  have hordered : ordered.valid :=
    (ContextExpansion.alignToTraversal_valid
      ((side.succ B).succ A) hindex premise.context).mpr premise.valid
  exact {
    traversal := side.succ (Semiformula.or A B)
    context := ContextExpansion.orHead ordered
    valid := ContextExpansion.orHead_valid ordered hordered }

/--
Conjunction aligns both premise side contexts and merges them pointwise, so
witnesses from either premise contribute to the resulting expansion.
-/
def andRule {Gamma : LK.Sequent L} {A B : Proposition L}
    (left : SequentExpansion L (Gamma + Multiset.atom A))
    (right : SequentExpansion L (Gamma + Multiset.atom B)) :
    SequentExpansion L (Gamma + Multiset.atom (Semiformula.and A B)) := by
  let side : Multiset.Traversal Gamma := left.traversal.remove (a := A)
  let orderedLeft := ContextExpansion.alignToTraversal
    (side.succ A) left.traversal.coe_toList left.context
  let orderedRight := ContextExpansion.alignToTraversal
    (side.succ B) right.traversal.coe_toList right.context
  have hleft : orderedLeft.valid :=
    (ContextExpansion.alignToTraversal_valid
      (side.succ A) left.traversal.coe_toList left.context).mpr left.valid
  have hright : orderedRight.valid :=
    (ContextExpansion.alignToTraversal_valid
      (side.succ B) right.traversal.coe_toList right.context).mpr right.valid
  match orderedLeft, orderedRight, hleft, hright with
  | .cons a leftTail, .cons b rightTail, ha, hb =>
      exact {
        traversal := side.succ (Semiformula.and A B)
        context := .cons (Expansion.and a b) (ContextExpansion.merge leftTail rightTail)
        valid := ContextExpansion.and_valid leftTail rightTail a b ha hb }

end PRA243.Herbrand.SequentExpansion
