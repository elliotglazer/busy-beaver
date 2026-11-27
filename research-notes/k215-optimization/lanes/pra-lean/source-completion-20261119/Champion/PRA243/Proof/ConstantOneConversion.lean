module

public import Champion.PRA243.Meaning
import Champion.PRA243.Proof.RightIdentity

/-!
An internal conversion of supplied Horn derivations, in the frozen PRA243
coding. This implements the constant-one target adapter used after the
positive-instance equation compiler. It does not supply that compiler's input.
-/

public section

namespace PRA243.Proof.ConstantOneConversion

open PRA243.Horn

set_option autoImplicit false

attribute [local irreducible] compose pairing iterate equal imp

/-- Reflexivity is constructed from left projection and common origin. -/
private def eqRefl (a : Nat) : Derivation (equal a a) :=
  Derivation.mp (Derivation.left a zero)
    (Derivation.mp (Derivation.left a zero)
      (Derivation.commonOrigin a a (compose left (pairing a zero))))

/-- Symmetry uses the supplied derivation and a constructed reflexive proof. -/
private def eqSymm {a b : Nat} (h : Derivation (equal a b)) :
    Derivation (equal b a) :=
  Derivation.mp (eqRefl a) (Derivation.mp h (Derivation.commonOrigin b a a))

/-- Transitivity consumes both supplied derivations. -/
private def eqTrans {a b c : Nat} (hab : Derivation (equal a b))
    (hbc : Derivation (equal b c)) : Derivation (equal a c) :=
  Derivation.mp hbc (Derivation.mp (eqSymm hab) (Derivation.commonOrigin a c b))

private def composeFirstEq {a b : Nat} (h : Derivation (equal a b)) (c : Nat) :
    Derivation (equal (compose a c) (compose b c)) :=
  Derivation.mp h (Derivation.composeFirst a b c)

private def composeSecondEq {a b : Nat} (h : Derivation (equal a b)) (c : Nat) :
    Derivation (equal (compose c a) (compose c b)) :=
  Derivation.mp h (Derivation.composeSecond a b c)

/--
Turn an actual proof of zero equals constant one into the exact frozen Horn
target. The premise is a proof object consumed below, not a new Horn axiom.
-/
def fromConstantOne (h : Derivation (equal zero (compose succ zero))) :
    Derivation (equal zero succ) := by
  have zBase : Derivation (equal (compose zero base) zero) :=
    Derivation.zero base
  have zStep : Derivation (equal (compose zero advance) (compose succ zero)) :=
    eqTrans (Derivation.zero advance) h
  have zSolution : Derivation (equal zero (iterate zero succ)) :=
    Derivation.mp zStep (Derivation.mp zBase (Derivation.iterUnique zero zero succ))
  have lBase : Derivation (equal (compose left base) zero) :=
    Derivation.left zero identity
  have lStep : Derivation (equal (compose left advance) (compose succ left)) :=
    Derivation.left (compose succ left) right
  have lSolution : Derivation (equal left (iterate zero succ)) :=
    Derivation.mp lStep (Derivation.mp lBase (Derivation.iterUnique left zero succ))
  have leftZero : Derivation (equal left zero) :=
    eqTrans lSolution (eqSymm zSolution)
  let argument : Nat := pairing identity zero
  have identityZero : Derivation (equal identity zero) :=
    eqTrans
      (eqTrans (eqSymm (Derivation.left identity zero))
        (composeFirstEq leftZero argument))
      (Derivation.zero argument)
  have succZero : Derivation (equal succ zero) :=
    eqTrans
      (eqTrans (eqSymm (PRA243.Proof.rightIdentity succ))
        (composeSecondEq identityZero succ))
      (eqSymm h)
  exact eqSymm succZero

/-- The reverse conversion uses the zero rule, avoiding numerical code reduction. -/
def toConstantOne (h : Derivation (equal zero succ)) :
    Derivation (equal zero (compose succ zero)) :=
  eqTrans (eqSymm (Derivation.zero zero)) (composeFirstEq h zero)

end PRA243.Proof.ConstantOneConversion
