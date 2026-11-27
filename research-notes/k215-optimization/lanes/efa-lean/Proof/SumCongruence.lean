module
public import Champion.EFA303.Proof.Cartesian

/-!
Uniform SUM congruence in the retained numeric EFA303 bare calculus.
Source: raw-decoder-source-proof.txt:86-116 and
make_raw_decoder_evidence.py:86-103. The witness is constructed explicitly;
row19 consumes exactly its three equality proofs, with the third reversed.
-/

@[expose] public section
namespace EFA303.Proof.SumCongruence
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters
open Cartesian

/-- The exact argument D(f)=P(L,P(f,R)) used by retained row19. -/
def frame (f : Nat) : Nat := pairCode 5 (pairCode f 9)

/-- Erase the old-value coordinate while preserving the two original coordinates. -/
def erase : Nat := pairCode 5 (comp 9 9)

/-- The source witness W(b)=C(ADD,P(C(L,R),C(b,erase))). -/
def witness (b : Nat) : Nat := comp 13 (pairCode (comp 5 9) (comp b erase))

/-- The witness applied to D(f) adds b to the supplied old value f. -/
def witnessLayout (b f : Nat) :
    Bare (eqCode (comp (witness b) (frame f)) (comp 13 (pairCode f b))) :=
  let first : Bare (eqCode (comp (comp 5 9) (frame f)) f) :=
    trans (trans (compAssoc 5 9 (frame f))
      (compRight 5 (rightProjection 5 (pairCode f 9))))
      (leftProjection f 9)
  let last : Bare (eqCode (comp (comp 9 9) (frame f)) 9) :=
    trans (trans (compAssoc 9 9 (frame f))
      (compRight 9 (rightProjection 5 (pairCode f 9))))
      (rightProjection f 9)
  let erased : Bare (eqCode (comp erase (frame f)) (pairCode 5 9)) :=
    trans (compPair 5 (comp 9 9) (frame f))
      (pairCong (leftProjection 5 (pairCode f 9)) last)
  let second : Bare (eqCode (comp (comp b erase) (frame f)) b) :=
    trans (trans (compAssoc b erase (frame f)) (compRight b erased)) (row1 b)
  trans
    (trans (compAssoc 13 (pairCode (comp 5 9) (comp b erase)) (frame f))
      (compRight 13 (compPair (comp 5 9) (comp b erase) (frame f))))
    (compRight 13 (pairCong first second))

/-- Retained row6, at frozen list position6. -/
def sumBase (a b : Nat) :
    Bare (eqCode (comp (sumCode a b) (pairCode 0 25)) a) :=
  Bare.axiom a b 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

/-- Retained row7, at frozen list position7. -/
def sumStep (a b : Nat) :
    Bare (eqCode (comp (sumCode a b) (pairCode (comp 1 5) 9))
      (comp 13 (pairCode (sumCode a b) b))) :=
  Bare.axiom a b 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

/-- Retained row19 applied to three actual proof objects. -/
def compare (a b c : Nat)
    (base : Bare (eqCode (comp a (pairCode 0 25)) (comp b (pairCode 0 25))))
    (leftStep : Bare (eqCode (comp a (pairCode (comp 1 5) 9)) (comp c (frame a))))
    (rightStep : Bare (eqCode (comp c (frame b)) (comp b (pairCode (comp 1 5) 9)))) :
    Bare (eqCode a b) :=
  let rule : Bare (imp (eqCode (comp a (pairCode 0 25)) (comp b (pairCode 0 25)))
      (imp (eqCode (comp a (pairCode (comp 1 5) 9)) (comp c (frame a)))
      (imp (eqCode (comp c (frame b)) (comp b (pairCode (comp 1 5) 9))) (eqCode a b)))) :=
    Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))
  Bare.mp rightStep (Bare.mp leftStep (Bare.mp base rule))

/-- Congruence of SUM in both arguments, uniformly over every raw numeric code. -/
def sumCongruence {a a' b b' : Nat}
    (initial : Bare (eqCode a a')) (summand : Bare (eqCode b b')) :
    Bare (eqCode (sumCode a b) (sumCode a' b')) :=
  let base : Bare (eqCode (comp (sumCode a b) (pairCode 0 25))
      (comp (sumCode a' b') (pairCode 0 25))) :=
    trans (trans (sumBase a b) initial) (symm (sumBase a' b'))
  let first : Bare (eqCode (comp (sumCode a b) (pairCode (comp 1 5) 9))
      (comp (witness b) (frame (sumCode a b)))) :=
    trans (sumStep a b) (symm (witnessLayout b (sumCode a b)))
  let second : Bare (eqCode (comp (witness b) (frame (sumCode a' b')))
      (comp (sumCode a' b') (pairCode (comp 1 5) 9))) :=
    trans
      (trans (witnessLayout b (sumCode a' b'))
        (compRight 13 (pairCong (refl (sumCode a' b')) summand)))
      (symm (sumStep a' b'))
  compare (sumCode a b) (sumCode a' b') (witness b) base first second

end EFA303.Proof.SumCongruence
