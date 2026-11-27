module
public import Champion.EFA303.Proof.HornErasure

/-!
The atomic identity J25 equals P(L,R) in the bare retained EFA303 calculus.
The source is identity25-calibration.txt, lines 24-29, expanded in
NextIdentity-source-proof.txt. All five used schema families are retained.
-/

@[expose] public section
namespace EFA303.Proof.BareIdentity
open Calculus
open HornErasure (Bare)

/-- Retained original row1, at frozen list position2. -/
def rightIdentity (a : Nat) : Bare (eqCode (comp a 25) a) :=
  Bare.axiom a 0 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- Retained original row3, at frozen list position4. -/
def leftProjection (a b : Nat) : Bare (eqCode (comp 5 (pairCode a b)) a) :=
  Bare.axiom a b 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

/-- Retained original row4, at frozen list position5. -/
def rightProjection (a b : Nat) : Bare (eqCode (comp 9 (pairCode a b)) b) :=
  Bare.axiom a b 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

/-- Two actual proofs sharing a source give equality of their targets. -/
def commonOrigin {c a b : Nat} (left : Bare (eqCode c a))
    (right : Bare (eqCode c b)) : Bare (eqCode a b) :=
  let rule : Bare (imp (eqCode c a) (imp (eqCode c b) (eqCode a b))) :=
    Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))
  Bare.mp right (Bare.mp left rule)

/-- Reflexivity is derived, not added to the bare calculus. -/
def refl (a : Nat) : Bare (eqCode a a) :=
  let h := rightIdentity a
  commonOrigin h h

/-- Symmetry consumes an actual earlier equality proof. -/
def symm {a b : Nat} (h : Bare (eqCode a b)) : Bare (eqCode b a) :=
  commonOrigin h (refl a)

/-- Retained original row18 consumes the two actual projection equalities. -/
def pairExtensionality {a b : Nat}
    (left : Bare (eqCode (comp 5 a) (comp 5 b)))
    (right : Bare (eqCode (comp 9 a) (comp 9 b))) : Bare (eqCode a b) :=
  let rule : Bare (imp (eqCode (comp 5 a) (comp 5 b))
      (imp (eqCode (comp 9 a) (comp 9 b)) (eqCode a b))) :=
    Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  Bare.mp right (Bare.mp left rule)

/-- The closed bare proof of J25=P(L,R), with no local premises. -/
def identityEq : Bare (eqCode 25 (pairCode 5 9)) :=
  let left : Bare (eqCode (comp 5 25) (comp 5 (pairCode 5 9))) :=
    commonOrigin (symm (rightIdentity 5)) (symm (leftProjection 5 9))
  let right : Bare (eqCode (comp 9 25) (comp 9 (pairCode 5 9))) :=
    commonOrigin (symm (rightIdentity 9)) (symm (rightProjection 5 9))
  pairExtensionality left right

end EFA303.Proof.BareIdentity
