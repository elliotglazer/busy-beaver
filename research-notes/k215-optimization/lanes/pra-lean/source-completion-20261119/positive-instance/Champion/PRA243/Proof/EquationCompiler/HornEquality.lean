module

public import Champion.PRA243.Meaning

/-!
Proof constructors for the equation compiler, using the eleven frozen Horn
schemas. All parameters are raw natural codes. No code is decoded or assumed
distinct from another code, and no additional equality rule is introduced.
-/

public section
namespace PRA243.EquationCompiler

open PRA243.Horn
set_option autoImplicit false

attribute [local irreducible] compose pairing iterate equal imp

/-- Derive reflexivity using two copies of the same left-projection proof. -/
def eqRefl (a : Nat) : Derivation (equal a a) :=
  Derivation.mp (Derivation.left a zero)
    (Derivation.mp (Derivation.left a zero)
      (Derivation.commonOrigin a a (compose left (pairing a zero))))

/-- Consume the supplied equality proof to derive its reverse. -/
def eqSymm {a b : Nat} (h : Derivation (equal a b)) :
    Derivation (equal b a) :=
  Derivation.mp (eqRefl a) (Derivation.mp h (Derivation.commonOrigin b a a))

/-- Consume both earlier proof objects at their literal common middle code. -/
def eqTrans {a b c : Nat} (hab : Derivation (equal a b))
    (hbc : Derivation (equal b c)) : Derivation (equal a c) :=
  Derivation.mp hbc (Derivation.mp (eqSymm hab) (Derivation.commonOrigin a c b))

def composeFirstEq {a b : Nat} (h : Derivation (equal a b)) (c : Nat) :
    Derivation (equal (compose a c) (compose b c)) :=
  Derivation.mp h (Derivation.composeFirst a b c)

def composeSecondEq {a b : Nat} (h : Derivation (equal a b)) (c : Nat) :
    Derivation (equal (compose c a) (compose c b)) :=
  Derivation.mp h (Derivation.composeSecond a b c)

/-- Pair congruence is derived from projection, the supplied proofs and pairExt. -/
def pairCongruence {a b c d : Nat} (hab : Derivation (equal a b))
    (hcd : Derivation (equal c d)) : Derivation (equal (pairing a c) (pairing b d)) := by
  have hl : Derivation
      (equal (compose left (pairing a c)) (compose left (pairing b d))) :=
    eqTrans (Derivation.left a c) (eqTrans hab (eqSymm (Derivation.left b d)))
  have hr : Derivation
      (equal (compose right (pairing a c)) (compose right (pairing b d))) :=
    eqTrans (Derivation.right a c) (eqTrans hcd (eqSymm (Derivation.right b d)))
  exact Derivation.mp hr (Derivation.mp hl (Derivation.pairExt (pairing a c) (pairing b d)))

/-- Pair reconstruction is an actual derived proof, not an added eta schema. -/
def pairEta (a : Nat) :
    Derivation (equal (pairing (compose left a) (compose right a)) a) :=
  Derivation.mp (Derivation.right (compose left a) (compose right a))
    (Derivation.mp (Derivation.left (compose left a) (compose right a))
      (Derivation.pairExt (pairing (compose left a) (compose right a)) a))

/-- Composition distributes through a pair by comparing its two projections. -/
def pairComposition (a b v : Nat) :
    Derivation (equal (compose (pairing a b) v)
      (pairing (compose a v) (compose b v))) := by
  have hl : Derivation (equal (compose left (compose (pairing a b) v))
      (compose left (pairing (compose a v) (compose b v)))) :=
    eqTrans (eqSymm (Derivation.assoc left (pairing a b) v))
      (eqTrans (composeFirstEq (Derivation.left a b) v)
        (eqSymm (Derivation.left (compose a v) (compose b v))))
  have hr : Derivation (equal (compose right (compose (pairing a b) v))
      (compose right (pairing (compose a v) (compose b v)))) :=
    eqTrans (eqSymm (Derivation.assoc right (pairing a b) v))
      (eqTrans (composeFirstEq (Derivation.right a b) v)
        (eqSymm (Derivation.right (compose a v) (compose b v))))
  exact Derivation.mp hr (Derivation.mp hl
    (Derivation.pairExt (compose (pairing a b) v) (pairing (compose a v) (compose b v))))

/-- Left identity follows from pair distribution and derived pair reconstruction. -/
def leftIdentity (a : Nat) : Derivation (equal (compose identity a) a) :=
  eqTrans (pairComposition left right a) (pairEta a)

end PRA243.EquationCompiler
