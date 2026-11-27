module
public import Champion.EFA303.Proof.SubtractionDiagonal

/-!
The source internal-induction construction through its base and condition step.
The predicate body r is an unrestricted raw term code. All expressions retain
explicit composition syntax; Cartesian proof laws supply every normalization.
Source: sum_induction.py:77-103. The Boolean step and final row19 comparison
remain separate obligations, not assumptions of these declarations.
-/

@[expose] public section
namespace EFA303.Proof.InductionBase
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters
open Cartesian
open ArithmeticBase
open BooleanCases
open ZeroTestAddition
open SubtractionDiagonal

/-- The source Boolean implication. -/
def implication (a b : Nat) : Nat := neg (minus a b)

/-- The source predicate represented by its arbitrary body. -/
def predicate (r : Nat) : Nat := neg r

def predicateBase (r : Nat) : Nat := comp (predicate r) basePair

def predicateNext (r : Nat) : Nat := comp (predicate r) successorPair

def initial (r : Nat) : Nat := neg (predicateBase r)

def stepImplication (r : Nat) : Nat := implication (predicate r) (predicateNext r)

def badStep (r : Nat) : Nat := neg (stepImplication r)

def history (r : Nat) : Nat := sumCode (initial r) (badStep r)

def condition (r : Nat) : Nat := neg (history r)

def defect (r : Nat) : Nat := meet (condition r) (neg (predicate r))

/-- The checked N cubed = N identity after any raw substitution. -/
def negStable (a : Nat) : Bare (eqCode (neg (neg (neg a))) (neg a)) :=
  let normalized : Bare
      (eqCode (comp (comp zeroTest (comp zeroTest zeroTest)) a)
        (neg (neg (neg a)))) :=
    trans (compAssoc zeroTest (comp zeroTest zeroTest) a)
      (compRight zeroTest (compAssoc zeroTest zeroTest a))
  trans (symm normalized) (compLeft zeroTestTriple a)

/-- The history condition at zero is exactly the initial predicate value. -/
def conditionBase (r : Nat) :
    Bare (eqCode (comp (condition r) basePair) (predicateBase r)) :=
  let normalized : Bare
      (eqCode (comp (neg (neg (predicate r))) basePair)
        (neg (neg (predicateBase r)))) :=
    zeroTestSubstitution (zeroTestSubstitution (refl (predicateBase r)))
  let stable : Bare (eqCode (neg (neg (predicateBase r))) (predicateBase r)) :=
    trans (symm normalized) (compLeft (negStable r) basePair)
  trans (zeroTestSubstitution (row6 (initial r) (badStep r))) stable

/-- The accumulated defect starts at zero, by the literal subtraction diagonal. -/
def defectBase (r : Nat) : Bare (eqCode (comp (defect r) basePair) 0) :=
  let stable : Bare
      (eqCode (comp (neg (neg (predicate r))) basePair) (predicateBase r)) :=
    compLeft (negStable r) basePair
  trans (binaryApplied 17 (conditionBase r) stable)
    (subtractionDiagonal (predicateBase r))

/-- The history condition's exact successor equation before the Boolean step. -/
def conditionStep (r : Nat) :
    Bare (eqCode (comp (condition r) successorPair)
      (meet (condition r) (stepImplication r))) :=
  let stable : Bare (eqCode (neg (badStep r)) (stepImplication r)) :=
    negStable (minus (predicate r) (predicateNext r))
  let replacement : Bare
      (eqCode (meet (condition r) (neg (badStep r)))
        (meet (condition r) (stepImplication r))) :=
    compRight 17 (pairCong (refl (condition r)) (compRight zeroTest stable))
  trans
    (zeroTestSubstitution (SumCongruence.sumStep (initial r) (badStep r)))
    (trans (zeroTestAddition (history r) (badStep r)) replacement)

/-- The source defect step, up to the still-separate three-variable Boolean identity. -/
def defectStepBeforeBoolean (r : Nat) :
    Bare (eqCode (comp (defect r) successorPair)
      (meet (meet (condition r) (stepImplication r)) (neg (predicateNext r)))) :=
  let right : Bare
      (eqCode (comp (neg (neg (predicate r))) successorPair)
        (neg (neg (predicateNext r)))) :=
    zeroTestSubstitution (zeroTestSubstitution (refl (predicateNext r)))
  binaryApplied 17 (conditionStep r) right

end EFA303.Proof.InductionBase
