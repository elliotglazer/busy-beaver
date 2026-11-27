module
public import Champion.EFA303.Proof.BareIdentity

/-!
The six old composite-identity rows derived in the retained J25 calculus.
Source: identity25-calibration.txt:31-40 and identity25_adapters.py:16-26.
The row19 adapter consumes precisely its three original equality proofs.
-/

@[expose] public section
namespace EFA303.Proof.IdentityAdapters
open Calculus
open HornErasure (Bare)
open BareIdentity

/-- Transitivity uses the retained common-origin rule and derived symmetry. -/
def trans {a b c : Nat} (first : Bare (eqCode a b))
    (second : Bare (eqCode b c)) : Bare (eqCode a c) :=
  commonOrigin (symm first) second

/-- Retained original row16, at frozen list position15. -/
def compLeft {a b : Nat} (h : Bare (eqCode a b)) (c : Nat) :
    Bare (eqCode (comp a c) (comp b c)) :=
  let rule : Bare (imp (eqCode a b) (eqCode (comp a c) (comp b c))) :=
    Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))
  Bare.mp h rule

/-- Retained original row17, at frozen list position16. -/
def compRight (c : Nat) {a b : Nat} (h : Bare (eqCode a b)) :
    Bare (eqCode (comp c a) (comp c b)) :=
  let rule : Bare (imp (eqCode a b) (eqCode (comp c a) (comp c b))) :=
    Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
  Bare.mp h rule

/-- Pair congruence is derived from the two projections and extensionality. -/
def pairCong {a b c d : Nat} (left : Bare (eqCode a c))
    (right : Bare (eqCode b d)) :
    Bare (eqCode (pairCode a b) (pairCode c d)) :=
  pairExtensionality
    (trans (leftProjection a b) (trans left (symm (leftProjection c d))))
    (trans (rightProjection a b) (trans right (symm (rightProjection c d))))

/-- Replacing J by the composite identity in the base argument. -/
def baseEq : Bare (eqCode (pairCode 0 25) (pairCode 0 (pairCode 5 9))) :=
  pairCong (refl 0) identityEq

/-- Replacing J by the composite identity in the right-zero argument. -/
def rightZeroEq : Bare (eqCode (pairCode 25 0) (pairCode (pairCode 5 9) 0)) :=
  pairCong identityEq (refl 0)

/-- Exact old row1, uniformly in every raw natural parameter. -/
def row1 (a : Nat) : Bare (eqCode (comp a (pairCode 5 9)) a) :=
  trans (symm (compRight a identityEq)) (rightIdentity a)

/-- Exact old row6. No congruence for SUM is needed. -/
def row6 (a b : Nat) :
    Bare (eqCode (comp (sumCode a b) (pairCode 0 (pairCode 5 9))) a) :=
  let current : Bare (eqCode (comp (sumCode a b) (pairCode 0 25)) a) :=
    Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  trans (symm (compRight (sumCode a b) baseEq)) current

/-- Exact old row8, including the old identity on the right-hand side. -/
def row8 :
    Bare (eqCode (comp 13 (pairCode (pairCode 5 9) 0)) (pairCode 5 9)) :=
  let current : Bare (eqCode (comp 13 (pairCode 25 0)) 25) :=
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  trans (trans (symm (compRight 13 rightZeroEq)) current) identityEq

/-- Exact old row10, including the old identity on the right-hand side. -/
def row10 :
    Bare (eqCode (comp 17 (pairCode (pairCode 5 9) 0)) (pairCode 5 9)) :=
  let current : Bare (eqCode (comp 17 (pairCode 25 0)) 25) :=
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.head _)
  trans (trans (symm (compRight 17 rightZeroEq)) current) identityEq

/-- Exact old row11. -/
def row11 : Bare (eqCode (comp 17 (pairCode 0 (pairCode 5 9))) 0) :=
  let current : Bare (eqCode (comp 17 (pairCode 0 25)) 0) :=
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
  trans (symm (compRight 17 baseEq)) current

/--
The old row19 as a forward proof operation. Its three inputs are the actual
old Horn premises; this does not assert an internal implication theorem.
-/
def row19 (a b c : Nat)
    (base : Bare (eqCode (comp a (pairCode 0 (pairCode 5 9)))
      (comp b (pairCode 0 (pairCode 5 9)))))
    (leftStep : Bare (eqCode (comp a (pairCode (comp 1 5) 9))
      (comp c (pairCode 5 (pairCode a 9)))))
    (rightStep : Bare (eqCode (comp c (pairCode 5 (pairCode b 9)))
      (comp b (pairCode (comp 1 5) 9)))) : Bare (eqCode a b) :=
  let newBase : Bare (eqCode (comp a (pairCode 0 25)) (comp b (pairCode 0 25))) :=
    trans (trans (compRight a baseEq) base) (symm (compRight b baseEq))
  let rule : Bare (imp (eqCode (comp a (pairCode 0 25)) (comp b (pairCode 0 25)))
      (imp (eqCode (comp a (pairCode (comp 1 5) 9))
        (comp c (pairCode 5 (pairCode a 9))))
      (imp (eqCode (comp c (pairCode 5 (pairCode b 9)))
        (comp b (pairCode (comp 1 5) 9))) (eqCode a b)))) :=
    Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))
  Bare.mp rightStep (Bare.mp leftStep (Bare.mp newBase rule))

end EFA303.Proof.IdentityAdapters
