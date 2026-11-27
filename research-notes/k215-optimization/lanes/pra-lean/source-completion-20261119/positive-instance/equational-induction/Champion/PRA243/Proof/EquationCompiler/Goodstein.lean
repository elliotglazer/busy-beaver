module
public import Champion.PRA243.Proof.EquationCompiler.ParameterFreeRecursion

/-! The three-premise Goodstein rule is derived from two actual applications
of retained iteration uniqueness. The unary adapter adds and removes a dummy
parameter using proved projection/identity equations. No extra Horn rule. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- Carry index, candidate value and all parameters in the original order. -/
def goodsteinState (f : Nat) : Nat := pairing left (pairing f right)

/-- The candidate state at zero retains its actual base value. -/
def goodsteinStateBase (f : Nat) :
    Derivation (equal (compose (goodsteinState f) base)
      (recInitial (compose f base))) :=
  eqTrans (pairComposition left (pairing f right) base)
    (pairCongruence (Derivation.left zero identity)
      (eqTrans (pairComposition f right base)
        (pairCongruence (eqRefl (compose f base)) (Derivation.right zero identity))))

/-- The candidate state at the next index retains its actual next value. -/
def goodsteinStateStep (f : Nat) :
    Derivation (equal (compose (goodsteinState f) advance)
      (pairing (compose succ left) (pairing (compose f advance) right))) :=
  eqTrans (pairComposition left (pairing f right) advance)
    (pairCongruence (Derivation.left (compose succ left) right)
      (eqTrans (pairComposition f right advance)
        (pairCongruence (eqRefl (compose f advance))
          (Derivation.right (compose succ left) right))))

/-- The genuine recursion transition acts on that exact candidate state. -/
def goodsteinTransition (f w : Nat) :
    Derivation (equal (compose (recTransition w) (goodsteinState f))
      (pairing (compose succ left) (pairing (compose w (goodsteinState f)) right))) :=
  eqTrans (pairComposition (compose succ left)
      (pairing w (compose right right)) (goodsteinState f))
    (pairCongruence
      (eqTrans (Derivation.assoc succ left (goodsteinState f))
        (composeSecondEq (Derivation.left left (pairing f right)) succ))
      (eqTrans (pairComposition w (compose right right) (goodsteinState f))
        (pairCongruence (eqRefl (compose w (goodsteinState f)))
          (lastProjection left f right))))

/-- Consume exactly FB=GB, FT=W D(F), W D(G)=GT, with no PREM axiom. -/
def rawGoodstein (f g w : Nat)
    (sameBase : Derivation (equal (compose f base) (compose g base)))
    (leftStep : Derivation (equal (compose f advance) (compose w (goodsteinState f))))
    (rightStep : Derivation (equal (compose w (goodsteinState g)) (compose g advance))) :
    Derivation (equal f g) := by
  let initial := recInitial (compose g base)
  let transition := recTransition w
  have fb : Derivation (equal (compose (goodsteinState f) base) initial) :=
    eqTrans (goodsteinStateBase f)
      (pairCongruence (eqRefl zero) (pairCongruence sameBase (eqRefl identity)))
  have fs : Derivation (equal (compose (goodsteinState f) advance)
      (compose transition (goodsteinState f))) :=
    eqTrans (goodsteinStateStep f)
      (eqTrans (pairCongruence (eqRefl (compose succ left))
          (pairCongruence leftStep (eqRefl right)))
        (eqSymm (goodsteinTransition f w)))
  have gb : Derivation (equal (compose (goodsteinState g) base) initial) :=
    goodsteinStateBase g
  have gs : Derivation (equal (compose (goodsteinState g) advance)
      (compose transition (goodsteinState g))) :=
    eqTrans (goodsteinStateStep g)
      (eqTrans (pairCongruence (eqRefl (compose succ left))
          (pairCongruence (eqSymm rightStep) (eqRefl right)))
        (eqSymm (goodsteinTransition g w)))
  have fu : Derivation (equal (goodsteinState f) (iterate initial transition)) :=
    Derivation.mp fs (Derivation.mp fb (Derivation.iterUnique (goodsteinState f) initial transition))
  have gu : Derivation (equal (goodsteinState g) (iterate initial transition)) :=
    Derivation.mp gs (Derivation.mp gb (Derivation.iterUnique (goodsteinState g) initial transition))
  exact eqTrans (eqSymm (middleProjection left f right))
    (eqTrans (composeSecondEq (eqTrans fu (eqSymm gu)) (compose left right))
      (middleProjection left g right))

/-- Lift an ordinary unary candidate to an ignored-parameter context at zero. -/
def goodsteinLiftBase (f : Nat) :
    Derivation (equal (compose (compose f left) base) (compose f zero)) :=
  eqTrans (Derivation.assoc f left base)
    (composeSecondEq (Derivation.left zero identity) f)

/-- Lift the unary successor input, without losing the active index. -/
def goodsteinLiftStep (f : Nat) :
    Derivation (equal (compose (compose f left) advance) (compose (compose f succ) left)) :=
  eqTrans (Derivation.assoc f left advance)
    (eqTrans (composeSecondEq (Derivation.left (compose succ left) right) f)
      (eqSymm (Derivation.assoc f succ left)))

/-- Forget the added parameter from the exact three-coordinate state. -/
def goodsteinDropState (f : Nat) :
    Derivation (equal (compose recDrop (goodsteinState f)) (pairing left f)) :=
  eqTrans (pairComposition left (compose left right) (goodsteinState f))
    (pairCongruence (Derivation.left left (pairing f right))
      (middleProjection left f right))

/-- The lifted two-input update agrees with the original unary-context update. -/
def goodsteinLiftUpdate (f w : Nat) :
    Derivation (equal
      (compose (compose w recDrop) (goodsteinState (compose f left)))
      (compose (compose w (pairing identity f)) left)) :=
  eqTrans (Derivation.assoc w recDrop (goodsteinState (compose f left)))
    (eqTrans (composeSecondEq (goodsteinDropState (compose f left)) w)
      (eqTrans
        (eqSymm (composeSecondEq
          (eqTrans (pairComposition identity f left)
            (pairCongruence (leftIdentity left) (eqRefl (compose f left)))) w))
        (eqSymm (Derivation.assoc w (pairing identity f) left))))

/-- Recover a candidate after adding and then fixing the dummy parameter to zero. -/
def goodsteinEraseDummy (f : Nat) :
    Derivation (equal (compose (compose f left) recEmbed) f) :=
  eqTrans (Derivation.assoc f left recEmbed)
    (eqTrans (composeSecondEq (Derivation.left identity zero) f)
      (PRA243.Proof.rightIdentity f))

/-- The no-parameter rule is derived by real dummy transport, for arbitrary raw codes. -/
def rawGoodsteinZero (f g w : Nat)
    (sameBase : Derivation (equal (compose f zero) (compose g zero)))
    (leftStep : Derivation (equal (compose f succ) (compose w (pairing identity f))))
    (rightStep : Derivation (equal (compose w (pairing identity g)) (compose g succ))) :
    Derivation (equal f g) := by
  have lifted := rawGoodstein (compose f left) (compose g left) (compose w recDrop)
    (eqTrans (goodsteinLiftBase f) (eqTrans sameBase (eqSymm (goodsteinLiftBase g))))
    (eqTrans (goodsteinLiftStep f)
      (eqTrans (composeFirstEq leftStep left) (eqSymm (goodsteinLiftUpdate f w))))
    (eqTrans (goodsteinLiftUpdate g w)
      (eqTrans (composeFirstEq rightStep left) (eqSymm (goodsteinLiftStep g))))
  exact eqTrans (eqSymm (goodsteinEraseDummy f))
    (eqTrans (composeFirstEq lifted recEmbed) (goodsteinEraseDummy g))

end PRA243.EquationCompiler
