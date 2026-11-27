module
public import Champion.EFA303.Proof.ZeroTestAddition

/-!
The subtraction diagonal used by the source internal-induction base case.
The comparison witness is exactly C(L,R), the previous-value projection.
Source: sum_symbolic.py:184-188 and sum_induction.py:87-95.
-/

@[expose] public section
namespace EFA303.Proof.SubtractionDiagonal
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters
open Cartesian
open ArithmeticBase
open BooleanCases
open ZeroTestAddition (minus binaryApplied)
open SumCongruence (frame)

/-- The source witness C(L,R) extracts the value component of a row19 frame. -/
def previousValue (h : Nat) :
    Bare (eqCode (comp (comp 5 9) (frame h)) h) :=
  trans
    (trans (compAssoc 5 9 (frame h))
      (compRight 5 (rightProjection 5 (pairCode h 9))))
    (leftProjection h 9)

/-- The source comparison on the first coordinate, with its exact witness. -/
def subtractionOnFirst : Bare (eqCode (minus 5 5) 0) :=
  let base : Bare (eqCode (comp (minus 5 5) basePair) 0) :=
    trans (binaryApplied 17 (leftProjection 0 (pairCode 5 9))
      (leftProjection 0 (pairCode 5 9))) (subtractZero 0)
  let step : Bare (eqCode (comp (minus 5 5) successorPair) (minus 5 5)) :=
    trans (binaryApplied 17 (leftProjection (comp 1 5) 9)
      (leftProjection (comp 1 5) 9)) (subtractSuccessors 5 5)
  row19 (minus 5 5) 0 (comp 5 9)
    (trans base (symm (zeroComp basePair)))
    (trans step (symm (previousValue (minus 5 5))))
    (trans (previousValue 0) (symm (zeroComp successorPair)))

/-- A raw term minus itself is zero, by substitution into the source comparison. -/
def subtractionDiagonal (a : Nat) : Bare (eqCode (minus a a) 0) :=
  let normalized : Bare
      (eqCode (comp (minus 5 5) (pairCode a 0)) (minus a a)) :=
    binaryApplied 17 (leftProjection a 0) (leftProjection a 0)
  trans (symm normalized)
    (trans (compLeft subtractionOnFirst (pairCode a 0)) (zeroComp (pairCode a 0)))

end EFA303.Proof.SubtractionDiagonal
