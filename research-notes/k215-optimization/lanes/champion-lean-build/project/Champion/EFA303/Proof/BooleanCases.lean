module
public import Champion.EFA303.Proof.ArithmeticBase
public import Champion.EFA303.Proof.SumCongruence

/-!
The source zero/successor case rule and the Boolean identity N cubed = N.
The case rule is derived from retained row19 with an explicit witness that
forgets its previous-value coordinate. Its premises are actual equality
proof objects. No induction or semantic case principle is assumed.
Source: sum_boolean.py:21-29 and sum_induction.py:63-65.
-/

@[expose] public section
namespace EFA303.Proof.BooleanCases
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters
open Cartesian
open ArithmeticBase
open SumCongruence (frame erase)

/-- The source's zero section, using the composite identity. -/
def basePair : Nat := pairCode 0 (pairCode 5 9)

/-- The source's successor section T. -/
def successorPair : Nat := pairCode (comp 1 5) 9

/-- Erasing a row19 frame leaves the original argument unchanged. -/
def eraseFrame (h : Nat) :
    Bare (eqCode (comp erase (frame h)) (pairCode 5 9)) :=
  let last : Bare (eqCode (comp (comp 9 9) (frame h)) 9) :=
    trans (trans (compAssoc 9 9 (frame h))
      (compRight 9 (rightProjection 5 (pairCode h 9))))
      (rightProjection h 9)
  trans (compPair 5 (comp 9 9) (frame h))
    (pairCong (leftProjection 5 (pairCode h 9)) last)

/-- The source witness evaluates the successor case and ignores the old value. -/
def caseWitness (f : Nat) : Nat := comp (comp f successorPair) erase

/-- The witness gives the same successor case for every previous-value term. -/
def caseWitnessFrame (f h : Nat) :
    Bare (eqCode (comp (caseWitness f) (frame h)) (comp f successorPair)) :=
  trans
    (trans (compAssoc (comp f successorPair) erase (frame h))
      (compRight (comp f successorPair) (eraseFrame h)))
    (row1 (comp f successorPair))

/-- Exact source case rule, constructed by applying row19 to three proofs. -/
def caseSplit (f g : Nat)
    (base : Bare (eqCode (comp f basePair) (comp g basePair)))
    (step : Bare (eqCode (comp f successorPair) (comp g successorPair))) :
    Bare (eqCode f g) :=
  row19 f g (caseWitness f) base
    (symm (caseWitnessFrame f f))
    (trans (caseWitnessFrame f g) step)

/-- Lifting a unary function to the first coordinate preserves its zero case. -/
def unaryBase (f : Nat) :
    Bare (eqCode (comp (comp f 5) basePair) (comp f 0)) :=
  trans (compAssoc f 5 basePair) (compRight f (leftProjection 0 (pairCode 5 9)))

/-- Lifting a unary function to the first coordinate preserves its successor case. -/
def unaryStep (f : Nat) :
    Bare (eqCode (comp (comp f 5) successorPair) (comp (comp f 1) 5)) :=
  trans
    (trans (compAssoc f 5 successorPair) (compRight f (leftProjection (comp 1 5) 9)))
    (symm (compAssoc f 1 5))

/-- Substitute the identity into a lifted unary function. -/
def unaryRecover (f : Nat) :
    Bare (eqCode (comp (comp f 5) (pairCode (pairCode 5 9) 0)) f) :=
  trans
    (trans (compAssoc f 5 (pairCode (pairCode 5 9) 0))
      (compRight f (leftProjection (pairCode 5 9) 0)))
    (row1 f)

/-- Unary zero/successor cases, derived by the source's first-coordinate lift. -/
def unaryCaseSplit (f g : Nat)
    (base : Bare (eqCode (comp f 0) (comp g 0)))
    (step : Bare (eqCode (comp f 1) (comp g 1))) : Bare (eqCode f g) :=
  let liftedBase : Bare (eqCode (comp (comp f 5) basePair)
      (comp (comp g 5) basePair)) :=
    trans (unaryBase f) (trans base (symm (unaryBase g)))
  let liftedStep : Bare (eqCode (comp (comp f 5) successorPair)
      (comp (comp g 5) successorPair)) :=
    trans (unaryStep f) (trans (compLeft step 5) (symm (unaryStep g)))
  let lifted : Bare (eqCode (comp f 5) (comp g 5)) :=
    caseSplit (comp f 5) (comp g 5) liftedBase liftedStep
  trans (symm (unaryRecover f))
    (trans (compLeft lifted (pairCode (pairCode 5 9) 0)) (unaryRecover g))

/-- N sends the constant one to zero, as a substitution into its successor law. -/
def zeroTestOne : Bare (eqCode (comp zeroTest one) 0) :=
  trans (symm (compAssoc zeroTest 1 0))
    (trans (compLeft zeroTestSuccessor 0) (zeroComp 0))

/-- The source Boolean stability identity N cubed = N. -/
def zeroTestTriple :
    Bare (eqCode (comp zeroTest (comp zeroTest zeroTest)) zeroTest) :=
  let doubleZero : Bare (eqCode (comp (comp zeroTest zeroTest) 0) 0) :=
    trans (compAssoc zeroTest zeroTest 0)
      (trans (compRight zeroTest zeroTestZero) zeroTestOne)
  let tripleZero : Bare
      (eqCode (comp (comp zeroTest (comp zeroTest zeroTest)) 0) one) :=
    trans (compAssoc zeroTest (comp zeroTest zeroTest) 0)
      (trans (compRight zeroTest doubleZero) zeroTestZero)
  let doubleStep : Bare (eqCode (comp (comp zeroTest zeroTest) 1) one) :=
    trans (compAssoc zeroTest zeroTest 1)
      (trans (compRight zeroTest zeroTestSuccessor) zeroTestZero)
  let tripleStep : Bare
      (eqCode (comp (comp zeroTest (comp zeroTest zeroTest)) 1) 0) :=
    trans (compAssoc zeroTest (comp zeroTest zeroTest) 1)
      (trans (compRight zeroTest doubleStep) zeroTestOne)
  unaryCaseSplit (comp zeroTest (comp zeroTest zeroTest)) zeroTest
    (trans tripleZero (symm zeroTestZero))
    (trans tripleStep (symm zeroTestSuccessor))

end EFA303.Proof.BooleanCases
