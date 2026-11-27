module
public import Champion.EFA303.Proof.BooleanCases

/-!
The next arithmetic Boolean identity in the source EFA interpretation:
N(a+b) = N(a) AND N(b). The bound N(a) truncated-minus 1 = 0 is derived
by zero/successor cases. The main comparison uses the source witness zero.
Source: sum_induction.py:63-77 and reverse-interpretation.txt:51-54.
-/

@[expose] public section
namespace EFA303.Proof.ZeroTestAddition
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters
open Cartesian
open ArithmeticBase
open BooleanCases
open SumCongruence (frame)

/-- Literal application of the source zero test. -/
def neg (a : Nat) : Nat := comp zeroTest a

/-- Literal binary addition. -/
def add (a b : Nat) : Nat := comp 13 (pairCode a b)

/-- Literal proper subtraction. -/
def minus (a b : Nat) : Nat := comp 17 (pairCode a b)

/-- The source conjunction a AND b = a truncated-minus N(b). -/
def meet (a b : Nat) : Nat := minus a (neg b)

/-- Transport an actual substitution equality through the zero test. -/
def zeroTestSubstitution {a b h : Nat} (p : Bare (eqCode (comp a h) b)) :
    Bare (eqCode (comp (neg a) h) (neg b)) :=
  trans (compAssoc zeroTest a h) (compRight zeroTest p)

/-- Binary substitution with two already supplied literal equality proofs. -/
def binaryApplied (op : Nat) {a a' b b' h : Nat}
    (left : Bare (eqCode (comp a h) a'))
    (right : Bare (eqCode (comp b h) b')) :
    Bare (eqCode (comp (comp op (pairCode a b)) h) (comp op (pairCode a' b'))) :=
  trans (binarySubstitution op a b h) (compRight op (pairCong left right))

/-- The zero test vanishes after the successor of any raw term. -/
def zeroTestAfterSuccessor (a : Nat) : Bare (eqCode (neg (comp 1 a)) 0) :=
  trans (symm (compAssoc zeroTest 1 a))
    (trans (compLeft zeroTestSuccessor a) (zeroComp a))

/-- The source bound N(x) truncated-minus one = zero, by unary cases. -/
def zeroTestBound : Bare (eqCode (minus zeroTest one) 0) :=
  let base : Bare (eqCode (comp (minus zeroTest one) 0) 0) :=
    trans (binaryApplied 17 zeroTestZero (oneComp 0))
      (trans (subtractSuccessors 0 0) (subtractZero 0))
  let step : Bare (eqCode (comp (minus zeroTest one) 1) 0) :=
    trans (binaryApplied 17 zeroTestSuccessor (oneComp 1)) (zeroSubtract one)
  unaryCaseSplit (minus zeroTest one) 0
    (trans base (symm (zeroComp 0)))
    (trans step (symm (zeroComp 1)))

/-- The same bound after any raw substitution. -/
def zeroTestBoundAt (a : Nat) : Bare (eqCode (minus (neg a) one) 0) :=
  let normalized : Bare
      (eqCode (comp (minus zeroTest one) a) (minus (neg a) one)) :=
    binaryApplied 17 (refl (comp zeroTest a)) (oneComp a)
  trans (symm normalized) (trans (compLeft zeroTestBound a) (zeroComp a))

/-- Retained original row9, at frozen list position9. -/
def additionSuccessorRow :
    Bare (eqCode (add 5 (comp 1 9)) (comp 1 13)) :=
  Bare.axiom 0 0 0 (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))

/-- Addition's retained successor equation, instantiated by arbitrary raw terms. -/
def additionSuccessor (a b : Nat) :
    Bare (eqCode (add a (comp 1 b)) (comp 1 (add a b))) :=
  let right : Bare (eqCode (comp (comp 1 9) (pairCode a b)) (comp 1 b)) :=
    trans (compAssoc 1 9 (pairCode a b)) (compRight 1 (rightProjection a b))
  let normalized : Bare
      (eqCode (comp (add 5 (comp 1 9)) (pairCode a b)) (add a (comp 1 b))) :=
    binaryApplied 13 (leftProjection a b) right
  trans (symm normalized)
    (trans (compLeft additionSuccessorRow (pairCode a b))
      (compAssoc 1 13 (pairCode a b)))

/-- The source compares in the second addend by swapping the two projections. -/
def sumTest : Nat := neg (add 9 5)

/-- The corresponding conjunction with the same argument order. -/
def sumConjunction : Nat := meet (neg 9) (neg 5)

/-- Both source functions have the same zero section, the original zero test. -/
def sumTestBase : Bare (eqCode (comp sumTest basePair) zeroTest) :=
  let sumBase : Bare (eqCode (comp (add 9 5) basePair) (pairCode 5 9)) :=
    trans (binaryApplied 13 (rightProjection 0 (pairCode 5 9))
      (leftProjection 0 (pairCode 5 9))) row8
  trans (zeroTestSubstitution sumBase) (row1 zeroTest)

def sumConjunctionBase : Bare (eqCode (comp sumConjunction basePair) zeroTest) :=
  let left : Bare (eqCode (comp (neg 9) basePair) zeroTest) :=
    trans (zeroTestSubstitution (rightProjection 0 (pairCode 5 9))) (row1 zeroTest)
  let once : Bare (eqCode (comp (neg 5) basePair) one) :=
    trans (zeroTestSubstitution (leftProjection 0 (pairCode 5 9))) zeroTestZero
  let twice : Bare (eqCode (comp (neg (neg 5)) basePair) 0) :=
    trans (zeroTestSubstitution once) zeroTestOne
  trans (binaryApplied 17 left twice) (subtractZero zeroTest)

/-- A sum with a successor second argument has zero zero-test. -/
def sumTestStep : Bare (eqCode (comp sumTest successorPair) 0) :=
  let sumStep : Bare
      (eqCode (comp (add 9 5) successorPair) (comp 1 (add 9 5))) :=
    trans (binaryApplied 13 (rightProjection (comp 1 5) 9)
      (leftProjection (comp 1 5) 9)) (additionSuccessor 9 5)
  trans (zeroTestSubstitution sumStep) (zeroTestAfterSuccessor (add 9 5))

/-- The conjunction's successor section vanishes by the previously derived bound. -/
def sumConjunctionStep : Bare (eqCode (comp sumConjunction successorPair) 0) :=
  let left : Bare (eqCode (comp (neg 9) successorPair) (neg 9)) :=
    zeroTestSubstitution (rightProjection (comp 1 5) 9)
  let once : Bare (eqCode (comp (neg 5) successorPair) 0) :=
    trans (zeroTestSubstitution (leftProjection (comp 1 5) 9))
      (zeroTestAfterSuccessor 5)
  let twice : Bare (eqCode (comp (neg (neg 5)) successorPair) one) :=
    trans (zeroTestSubstitution once) zeroTestZero
  trans (binaryApplied 17 left twice) (zeroTestBoundAt 9)

/-- Exact source row19 comparison with witness zero and all three supplied proofs. -/
def swappedZeroTestAddition : Bare (eqCode sumTest sumConjunction) :=
  row19 sumTest sumConjunction 0
    (trans sumTestBase (symm sumConjunctionBase))
    (trans sumTestStep (symm (zeroComp (frame sumTest))))
    (trans (zeroComp (frame sumConjunction)) (symm sumConjunctionStep))

/-- N(a+b) = N(a) AND N(b), uniformly in all raw natural term codes. -/
def zeroTestAddition (a b : Nat) :
    Bare (eqCode (neg (add a b)) (meet (neg a) (neg b))) :=
  let sumAt : Bare (eqCode (comp sumTest (pairCode b a)) (neg (add a b))) :=
    zeroTestSubstitution
      (binaryApplied 13 (rightProjection b a) (leftProjection b a))
  let leftAt : Bare (eqCode (comp (neg 9) (pairCode b a)) (neg a)) :=
    zeroTestSubstitution (rightProjection b a)
  let rightAt : Bare (eqCode (comp (neg (neg 5)) (pairCode b a)) (neg (neg b))) :=
    zeroTestSubstitution (zeroTestSubstitution (leftProjection b a))
  let conjunctionAt : Bare
      (eqCode (comp sumConjunction (pairCode b a)) (meet (neg a) (neg b))) :=
    binaryApplied 17 leftAt rightAt
  trans (symm sumAt)
    (trans (compLeft swappedZeroTestAddition (pairCode b a)) conjunctionAt)

end EFA303.Proof.ZeroTestAddition
