module
public import Champion.EFA303.Proof.InductionBase

/-!
The three-variable Boolean identity used by the source induction step.
The proof derives a bounded-subtraction identity by the existing case rule,
then splits on the third raw variable. Every premise is an AX/MP derivation.
Source: sum_boolean.py:47-51 and sum_induction.py:103-107.
-/

@[expose] public section
namespace EFA303.Proof.InductionBoolean
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters
open Cartesian
open ArithmeticBase
open BooleanCases
open ZeroTestAddition
open InductionBase (implication negStable)

/-- The source conjunction respects supplied literal equality proofs. -/
def meetCong {a a' b b' : Nat} (left : Bare (eqCode a a'))
    (right : Bare (eqCode b b')) : Bare (eqCode (meet a b) (meet a' b')) :=
  compRight 17 (pairCong left (compRight zeroTest right))

/-- Substitute into conjunction using actual proofs for its two operands. -/
def meetApplied {a a' b b' h : Nat}
    (left : Bare (eqCode (comp a h) a')) (right : Bare (eqCode (comp b h) b')) :
    Bare (eqCode (comp (meet a b) h) (meet a' b')) :=
  binaryApplied 17 left (zeroTestSubstitution right)

/-- Substitute into the source implication. -/
def implicationApplied {a a' b b' h : Nat}
    (left : Bare (eqCode (comp a h) a')) (right : Bare (eqCode (comp b h) b')) :
    Bare (eqCode (comp (implication a b) h) (implication a' b')) :=
  zeroTestSubstitution (binaryApplied 17 left right)

/-- A Boolean value remains bounded by one after proper subtraction. -/
def boundedSubtractionFirst :
    Bare (eqCode (minus (minus (neg 5) 9) one) 0) :=
  let innerBase : Bare
      (eqCode (comp (minus (neg 5) 9) basePair) zeroTest) :=
    binaryApplied 17
      (trans (zeroTestSubstitution (leftProjection 0 (pairCode 5 9))) zeroTestZero)
      (rightProjection 0 (pairCode 5 9))
  let base : Bare (eqCode (comp (minus (minus (neg 5) 9) one) basePair) 0) :=
    trans (binaryApplied 17 innerBase (oneComp basePair)) zeroTestBound
  let innerStep : Bare (eqCode (comp (minus (neg 5) 9) successorPair) 0) :=
    trans (binaryApplied 17
      (trans (zeroTestSubstitution (leftProjection (comp 1 5) 9))
        (zeroTestAfterSuccessor 5))
      (rightProjection (comp 1 5) 9)) (zeroSubtract 9)
  let step : Bare (eqCode (comp (minus (minus (neg 5) 9) one) successorPair) 0) :=
    trans (binaryApplied 17 innerStep (oneComp successorPair)) (zeroSubtract one)
  caseSplit (minus (minus (neg 5) 9) one) 0
    (trans base (symm (zeroComp basePair)))
    (trans step (symm (zeroComp successorPair)))

/-- The same bound for arbitrary raw terms, by pair substitution. -/
def boundedSubtraction (a b : Nat) :
    Bare (eqCode (minus (minus (neg a) b) one) 0) :=
  let inner : Bare
      (eqCode (comp (minus (neg 5) 9) (pairCode a b)) (minus (neg a) b)) :=
    binaryApplied 17 (zeroTestSubstitution (leftProjection a b)) (rightProjection a b)
  let normalized : Bare
      (eqCode (comp (minus (minus (neg 5) 9) one) (pairCode a b))
        (minus (minus (neg a) b) one)) :=
    binaryApplied 17 inner (oneComp (pairCode a b))
  trans (symm normalized)
    (trans (compLeft boundedSubtractionFirst (pairCode a b)) (zeroComp (pairCode a b)))

/-- Left side of the source identity at Boolean values N(a),N(b),N(c). -/
def booleanLeft (a b c : Nat) : Nat :=
  meet (meet (neg a) (implication (neg b) (neg c))) (neg (neg c))

/-- Right side of the source identity, at the same Boolean values. -/
def booleanRight (a b c : Nat) : Nat :=
  meet (meet (neg a) (neg (neg b))) (neg (neg c))

/-- Literal substitution through the complete left expression. -/
def booleanLeftApplied {a a' b b' c c' h : Nat}
    (ha : Bare (eqCode (comp a h) a')) (hb : Bare (eqCode (comp b h) b'))
    (hc : Bare (eqCode (comp c h) c')) :
    Bare (eqCode (comp (booleanLeft a b c) h) (booleanLeft a' b' c')) :=
  meetApplied
    (meetApplied (zeroTestSubstitution ha)
      (implicationApplied (zeroTestSubstitution hb) (zeroTestSubstitution hc)))
    (zeroTestSubstitution (zeroTestSubstitution hc))

/-- Literal substitution through the complete right expression. -/
def booleanRightApplied {a a' b b' c c' h : Nat}
    (ha : Bare (eqCode (comp a h) a')) (hb : Bare (eqCode (comp b h) b'))
    (hc : Bare (eqCode (comp c h) c')) :
    Bare (eqCode (comp (booleanRight a b c) h) (booleanRight a' b' c')) :=
  meetApplied
    (meetApplied (zeroTestSubstitution ha) (zeroTestSubstitution (zeroTestSubstitution hb)))
    (zeroTestSubstitution (zeroTestSubstitution hc))

/-- If the third raw variable is zero, both sides vanish by the proved bound. -/
def booleanAtZero (a b : Nat) : Bare (eqCode (booleanLeft a b 0) (booleanRight a b 0)) :=
  let outer : Bare (eqCode (neg (neg (neg 0))) one) :=
    trans (negStable 0) zeroTestZero
  let left : Bare (eqCode (booleanLeft a b 0) 0) :=
    trans (compRight 17
      (pairCong (refl (meet (neg a) (implication (neg b) (neg 0)))) outer))
      (boundedSubtraction a (neg (implication (neg b) (neg 0))))
  let right : Bare (eqCode (booleanRight a b 0) 0) :=
    trans (compRight 17 (pairCong (refl (meet (neg a) (neg (neg b)))) outer))
      (boundedSubtraction a (neg (neg (neg b))))
  trans left (symm right)

/-- If the third raw variable is a successor, implication reduces to negation. -/
def booleanAtSuccessor (a b c : Nat) :
    Bare (eqCode (booleanLeft a b (comp 1 c)) (booleanRight a b (comp 1 c))) :=
  let outer : Bare (eqCode (neg (neg (neg (comp 1 c)))) 0) :=
    trans (negStable (comp 1 c)) (zeroTestAfterSuccessor c)
  let impToNeg : Bare
      (eqCode (implication (neg b) (neg (comp 1 c))) (neg (neg b))) :=
    trans
      (compRight zeroTest
        (compRight 17 (pairCong (refl (neg b)) (zeroTestAfterSuccessor c))))
      (compRight zeroTest (subtractZero (neg b)))
  let left : Bare
      (eqCode (booleanLeft a b (comp 1 c)) (meet (neg a) (neg (neg b)))) :=
    trans
      (trans (compRight 17
        (pairCong (refl (meet (neg a) (implication (neg b) (neg (comp 1 c))))) outer))
        (subtractZero (meet (neg a) (implication (neg b) (neg (comp 1 c))))))
      (meetCong (refl (neg a)) impToNeg)
  let right : Bare
      (eqCode (booleanRight a b (comp 1 c)) (meet (neg a) (neg (neg b)))) :=
    trans (compRight 17 (pairCong (refl (meet (neg a) (neg (neg b)))) outer))
      (subtractZero (meet (neg a) (neg (neg b))))
  trans left (symm right)

/-- A parameter projection is unchanged by a successor of the first coordinate. -/
def parameterStep (p : Nat) :
    Bare (eqCode (comp (comp p 9) successorPair) (comp p 9)) :=
  trans (compAssoc p 9 successorPair) (compRight p (rightProjection (comp 1 5) 9))

/-- At the zero section, a parameter projection is its original unary function. -/
def parameterBase (p : Nat) : Bare (eqCode (comp (comp p 9) basePair) p) :=
  trans
    (trans (compAssoc p 9 basePair) (compRight p (rightProjection 0 (pairCode 5 9))))
    (row1 p)

/-- The identity on an arbitrary triple, obtained by the derived zero/successor case rule. -/
def booleanOnTriple :
    Bare (eqCode (booleanLeft (comp 5 9) (comp 9 9) 5)
      (booleanRight (comp 5 9) (comp 9 9) 5)) :=
  let base : Bare
      (eqCode (comp (booleanLeft (comp 5 9) (comp 9 9) 5) basePair)
        (comp (booleanRight (comp 5 9) (comp 9 9) 5) basePair)) :=
    trans
      (booleanLeftApplied (parameterBase 5) (parameterBase 9)
        (leftProjection 0 (pairCode 5 9)))
      (trans (booleanAtZero 5 9)
        (symm (booleanRightApplied (parameterBase 5) (parameterBase 9)
          (leftProjection 0 (pairCode 5 9)))))
  let step : Bare
      (eqCode (comp (booleanLeft (comp 5 9) (comp 9 9) 5) successorPair)
        (comp (booleanRight (comp 5 9) (comp 9 9) 5) successorPair)) :=
    trans
      (booleanLeftApplied (parameterStep 5) (parameterStep 9)
        (leftProjection (comp 1 5) 9))
      (trans (booleanAtSuccessor (comp 5 9) (comp 9 9) 5)
        (symm (booleanRightApplied (parameterStep 5) (parameterStep 9)
          (leftProjection (comp 1 5) 9))))
  caseSplit (booleanLeft (comp 5 9) (comp 9 9) 5)
    (booleanRight (comp 5 9) (comp 9 9) 5) base step

/-- Exact source Boolean induction-step identity for unrestricted raw a,b,c. -/
def inductionBoolean (a b c : Nat) :
    Bare (eqCode (booleanLeft a b c) (booleanRight a b c)) :=
  let ha : Bare (eqCode (comp (comp 5 9) (pairCode c (pairCode a b))) a) :=
    trans
      (trans (compAssoc 5 9 (pairCode c (pairCode a b)))
        (compRight 5 (rightProjection c (pairCode a b))))
      (leftProjection a b)
  let hb : Bare (eqCode (comp (comp 9 9) (pairCode c (pairCode a b))) b) :=
    trans
      (trans (compAssoc 9 9 (pairCode c (pairCode a b)))
        (compRight 9 (rightProjection c (pairCode a b))))
      (rightProjection a b)
  let hc := leftProjection c (pairCode a b)
  trans (symm (booleanLeftApplied ha hb hc))
    (trans (compLeft booleanOnTriple (pairCode c (pairCode a b)))
      (booleanRightApplied ha hb hc))

end EFA303.Proof.InductionBoolean
