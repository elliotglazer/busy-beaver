module
public import Champion.EFA303.Proof.Cartesian

/-! Arithmetic base equations from sum_symbolic.py:170-176 and its substitution operations. -/
@[expose] public section
namespace EFA303.Proof.ArithmeticBase
open Calculus
open HornErasure (Bare)
open BareIdentity IdentityAdapters Cartesian

def one : Nat := comp 1 0
def predecessor : Nat := comp 17 (pairCode (pairCode 5 9) one)
def zeroTest : Nat := comp 17 (pairCode one (pairCode 5 9))

def zeroComp (a : Nat) : Bare (eqCode (comp 0 a) 0) :=
  Bare.axiom a 0 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

def oneComp (a : Nat) : Bare (eqCode (comp one a) one) :=
  trans (compAssoc 1 0 a) (compRight 1 (zeroComp a))

def binarySubstitution (op a b h : Nat) :
    Bare (eqCode (comp (comp op (pairCode a b)) h)
      (comp op (pairCode (comp a h) (comp b h)))) :=
  trans (compAssoc op (pairCode a b) h) (compRight op (compPair a b h))

def addZero (a : Nat) : Bare (eqCode (comp 13 (pairCode a 0)) a) :=
  let normalized : Bare (eqCode (comp (comp 13 (pairCode (pairCode 5 9) 0)) a)
      (comp 13 (pairCode a 0))) :=
    trans (binarySubstitution 13 (pairCode 5 9) 0 a)
      (compRight 13 (pairCong (leftIdentity a) (zeroComp a)))
  trans (symm normalized) (trans (compLeft row8 a) (leftIdentity a))

def subtractZero (a : Nat) : Bare (eqCode (comp 17 (pairCode a 0)) a) :=
  let normalized : Bare (eqCode (comp (comp 17 (pairCode (pairCode 5 9) 0)) a)
      (comp 17 (pairCode a 0))) :=
    trans (binarySubstitution 17 (pairCode 5 9) 0 a)
      (compRight 17 (pairCong (leftIdentity a) (zeroComp a)))
  trans (symm normalized) (trans (compLeft row10 a) (leftIdentity a))

def zeroSubtract (a : Nat) : Bare (eqCode (comp 17 (pairCode 0 a)) 0) :=
  let normalized : Bare (eqCode (comp (comp 17 (pairCode 0 (pairCode 5 9))) a)
      (comp 17 (pairCode 0 a))) :=
    trans (binarySubstitution 17 0 (pairCode 5 9) a)
      (compRight 17 (pairCong (zeroComp a) (leftIdentity a)))
  trans (symm normalized) (trans (compLeft row11 a) (zeroComp a))

def subtractSuccessorsRow :
    Bare (eqCode (comp 17 (pairCode (comp 1 5) (comp 1 9))) 17) :=
  Bare.axiom 0 0 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))

def subtractSuccessors (a b : Nat) :
    Bare (eqCode (comp 17 (pairCode (comp 1 a) (comp 1 b)))
      (comp 17 (pairCode a b))) :=
  let left : Bare (eqCode (comp (comp 1 5) (pairCode a b)) (comp 1 a)) :=
    trans (compAssoc 1 5 (pairCode a b)) (compRight 1 (leftProjection a b))
  let right : Bare (eqCode (comp (comp 1 9) (pairCode a b)) (comp 1 b)) :=
    trans (compAssoc 1 9 (pairCode a b)) (compRight 1 (rightProjection a b))
  let normalized : Bare (eqCode
      (comp (comp 17 (pairCode (comp 1 5) (comp 1 9))) (pairCode a b))
      (comp 17 (pairCode (comp 1 a) (comp 1 b)))) :=
    trans (binarySubstitution 17 (comp 1 5) (comp 1 9) (pairCode a b))
      (compRight 17 (pairCong left right))
  trans (symm normalized) (compLeft subtractSuccessorsRow (pairCode a b))

def predecessorSuccessor :
    Bare (eqCode (comp predecessor 1) (pairCode 5 9)) :=
  let normalized : Bare (eqCode (comp predecessor 1) (comp 17 (pairCode 1 one))) :=
    trans (binarySubstitution 17 (pairCode 5 9) one 1)
      (compRight 17 (pairCong (leftIdentity 1) (oneComp 1)))
  let insertIdentity : Bare (eqCode (comp 17 (pairCode 1 one))
      (comp 17 (pairCode (comp 1 (pairCode 5 9)) one))) :=
    symm (compRight 17 (pairCong (row1 1) (refl one)))
  trans normalized
    (trans insertIdentity (trans (subtractSuccessors (pairCode 5 9) 0) row10))

def zeroTestZero : Bare (eqCode (comp zeroTest 0) one) :=
  let normalized : Bare (eqCode (comp zeroTest 0) (comp 17 (pairCode one 0))) :=
    trans (binarySubstitution 17 one (pairCode 5 9) 0)
      (compRight 17 (pairCong (oneComp 0) (leftIdentity 0)))
  trans normalized (subtractZero one)

def zeroTestSuccessor : Bare (eqCode (comp zeroTest 1) 0) :=
  let normalized : Bare (eqCode (comp zeroTest 1) (comp 17 (pairCode one 1))) :=
    trans (binarySubstitution 17 one (pairCode 5 9) 1)
      (compRight 17 (pairCong (oneComp 1) (leftIdentity 1)))
  let insertIdentity : Bare (eqCode (comp 17 (pairCode one 1))
      (comp 17 (pairCode one (comp 1 (pairCode 5 9))))) :=
    symm (compRight 17 (pairCong (refl one) (row1 1)))
  trans normalized
    (trans insertIdentity (trans (subtractSuccessors 0 (pairCode 5 9)) row11))

end EFA303.Proof.ArithmeticBase
