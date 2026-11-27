module
public import Champion.PRA243.Proof.EquationCompiler.RecursionEquations
public import Champion.PRA243.Proof.RightIdentity

/-! Exact no-parameter recursion transports. The removed right-identity schema
is consumed only through its existing proved Horn derivation. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- Add the fixed unused parameter to an ordinary unary recursion input. -/
def recEmbed : Nat := pairing identity zero

/-- Forget only the carried dummy from a three-coordinate recursion state. -/
def recDrop : Nat := pairing left (compose left right)

/-- The exact zero-parameter adapter already used by functionCode. -/
def noParameterRecCode (g h : Nat) : Nat :=
  compose (rawRecCode g (compose h recDrop)) recEmbed

/-- The embedded zero input is the raw base input applied to zero. -/
def recEmbedAtZero :
    Derivation (equal (compose recEmbed zero) (compose base zero)) :=
  eqTrans
    (eqTrans (pairComposition identity zero zero)
      (pairCongruence (leftIdentity zero) (Derivation.zero zero)))
    (eqSymm (eqTrans (pairComposition zero identity zero)
      (pairCongruence (Derivation.zero zero) (leftIdentity zero))))

/-- The embedded successor is the raw advance after embedding.
The successor right-identity use is an actual retained-calculus proof. -/
def recEmbedAtSucc :
    Derivation (equal (compose recEmbed succ) (compose advance recEmbed)) :=
  eqTrans
    (eqTrans (pairComposition identity zero succ)
      (pairCongruence (leftIdentity succ) (Derivation.zero succ)))
    (eqSymm (eqTrans (pairComposition (compose succ left) right recEmbed)
      (pairCongruence
        (eqTrans (Derivation.assoc succ left recEmbed)
          (eqTrans (composeSecondEq (Derivation.left identity zero) succ)
            (PRA243.Proof.rightIdentity succ)))
        (Derivation.right identity zero))))

/-- Drop the dummy from the actual reconstructed state after embedding. -/
def recDropAfterEmbed (x : Nat) :
    Derivation (equal
      (compose recDrop (compose (pairing left (pairing x right)) recEmbed))
      (pairing identity (compose x recEmbed))) :=
  eqTrans (eqSymm (Derivation.assoc recDrop (pairing left (pairing x right)) recEmbed))
    (eqTrans
      (composeFirstEq
        (eqTrans (pairComposition left (compose left right) (pairing left (pairing x right)))
          (pairCongruence (Derivation.left left (pairing x right)) (middleProjection left x right)))
        recEmbed)
      (eqTrans (pairComposition left x recEmbed)
        (pairCongruence (Derivation.left identity zero) (eqRefl (compose x recEmbed)))))

/-- The base law uses actual nullary syntax constancy, not a supplied equation. -/
def noParameterRecursionBase (g : StandardPRA.Function 0) (h : Nat) :
    Derivation (equal (compose (noParameterRecCode (functionCode g) h) zero) (functionCode g)) := by
  let step := compose h recDrop
  let x := rawRecCode (functionCode g) step
  exact eqTrans (Derivation.assoc x recEmbed zero)
    (eqTrans (composeSecondEq recEmbedAtZero x)
      (eqTrans (eqSymm (Derivation.assoc x base zero))
        (eqTrans (composeFirstEq (rawRecursionBase (functionCode g) step) zero)
          (nullaryConstancy g zero))))

/-- The unary step law is a uniform raw-code construction, with no proof inputs. -/
def noParameterRecursionStep (g h : Nat) :
    Derivation (equal (compose (noParameterRecCode g h) succ)
      (compose h (pairing identity (noParameterRecCode g h)))) := by
  let step := compose h recDrop
  let x := rawRecCode g step
  let state := pairing left (pairing x right)
  exact eqTrans (Derivation.assoc x recEmbed succ)
    (eqTrans (composeSecondEq recEmbedAtSucc x)
      (eqTrans (eqSymm (Derivation.assoc x advance recEmbed))
        (eqTrans (composeFirstEq (rawRecursionStep g step) recEmbed)
          (eqTrans (Derivation.assoc step state recEmbed)
            (eqTrans (Derivation.assoc h recDrop (compose state recEmbed))
              (composeSecondEq (recDropAfterEmbed x) h))))))

/-- The actual frozen zero-parameter constructor consumes its base transport. -/
def functionRecursionBaseZero (g : StandardPRA.Function 0) (h : StandardPRA.Function 2) :
    Derivation (equal (compose (functionCode (.primRec g h)) zero) (functionCode g)) :=
  noParameterRecursionBase g (functionCode h)

/-- The actual frozen zero-parameter constructor consumes its step transport. -/
def functionRecursionStepZero (g : StandardPRA.Function 0) (h : StandardPRA.Function 2) :
    Derivation (equal (compose (functionCode (.primRec g h)) succ)
      (compose (functionCode h) (pairing identity (functionCode (.primRec g h))))) :=
  noParameterRecursionStep (functionCode g) (functionCode h)

end PRA243.EquationCompiler
