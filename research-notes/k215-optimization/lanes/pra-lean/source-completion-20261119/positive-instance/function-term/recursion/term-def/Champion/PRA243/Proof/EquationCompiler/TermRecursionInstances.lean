module
public import Champion.PRA243.Proof.EquationCompiler.TermCompilation
public import Champion.PRA243.Proof.EquationCompiler.ParameterFreeRecursion

/-! Recursion DEF instances for the actual frozen Term datatype.
Both parameter-arity cases construct Horn proofs from the existing raw laws;
no defining equation or recursion correctness proof is an input. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
open PRA243.StandardPRA (finCase)
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- Apply the raw recursion base to the actual packed parameter tuple. -/
def baseOnArgument (v : Nat) :
    Derivation (equal (compose base v) (pairing zero v)) :=
  eqTrans (pairComposition zero identity v)
    (pairCongruence (Derivation.zero v) (leftIdentity v))

/-- Apply raw advance to the exact index/parameter pair. -/
def advanceOnPair (index parameters : Nat) :
    Derivation (equal (compose advance (pairing index parameters))
      (pairing (compose succ index) parameters)) :=
  eqTrans (pairComposition (compose succ left) right (pairing index parameters))
    (pairCongruence
      (eqTrans (Derivation.assoc succ left (pairing index parameters))
        (composeSecondEq (Derivation.left index parameters) succ))
      (Derivation.right index parameters))

/-- Apply the recursion state view to the actual pair, retaining its parameters. -/
def recursionViewOnPair (f index parameters : Nat) :
    Derivation (equal
      (compose (pairing left (pairing f right)) (pairing index parameters))
      (pairing index (pairing (compose f (pairing index parameters)) parameters))) :=
  eqTrans (pairComposition left (pairing f right) (pairing index parameters))
    (pairCongruence (Derivation.left index parameters)
      (eqTrans (pairComposition f right (pairing index parameters))
        (pairCongruence (eqRefl (compose f (pairing index parameters)))
          (Derivation.right index parameters))))

/-- REC0 for arbitrary actual terms, including the no-parameter case. -/
def recursionZeroInstance {k n : Nat} (g : StandardPRA.Function n)
    (h : StandardPRA.Function (n + 2))
    (args : Fin n → StandardPRA.Term (k + 1)) :
    Derivation (equal
      (termCode (.app (.primRec g h) (finCase StandardPRA.Term.zero args)))
      (termCode (.app g args))) := by
  cases n with
  | zero => exact functionRecursionBaseZero g h
  | succ n =>
      let f := functionCode (.primRec g h)
      let parameters := pack (n + 1) (fun i => termCode (args i))
      change Derivation (equal (compose f (pairing zero parameters))
        (compose (functionCode g) parameters))
      exact eqTrans (composeSecondEq (eqSymm (baseOnArgument parameters)) f)
        (eqTrans (eqSymm (Derivation.assoc f base parameters))
          (composeFirstEq (functionRecursionBase n g h) parameters))

/-- RECS for arbitrary actual index/parameter terms, with the frozen order. -/
def recursionSuccInstance {k n : Nat} (g : StandardPRA.Function n)
    (h : StandardPRA.Function (n + 2)) (index : StandardPRA.Term (k + 1))
    (args : Fin n → StandardPRA.Term (k + 1)) :
    Derivation (equal
      (termCode (.app (.primRec g h) (finCase (StandardPRA.Term.succ index) args)))
      (termCode (.app h (finCase index
        (finCase (.app (.primRec g h) (finCase index args)) args))))) := by
  cases n with
  | zero =>
      let f := functionCode (.primRec g h)
      let v := termCode index
      change Derivation (equal (compose f (compose succ v))
        (compose (functionCode h) (pairing v (compose f v))))
      exact eqTrans (eqSymm (Derivation.assoc f succ v))
        (eqTrans (composeFirstEq (functionRecursionStepZero g h) v)
          (eqTrans (Derivation.assoc (functionCode h) (pairing identity f) v)
            (composeSecondEq
              (eqTrans (pairComposition identity f v)
                (pairCongruence (leftIdentity v) (eqRefl (compose f v))))
              (functionCode h))))
  | succ n =>
      let f := functionCode (.primRec g h)
      let v := termCode index
      let parameters := pack (n + 1) (fun i => termCode (args i))
      let argument := pairing v parameters
      let state := pairing left (pairing f right)
      change Derivation (equal (compose f (pairing (compose succ v) parameters))
        (compose (functionCode h) (pairing v (pairing (compose f argument) parameters))))
      exact eqTrans (composeSecondEq (eqSymm (advanceOnPair v parameters)) f)
        (eqTrans (eqSymm (Derivation.assoc f advance argument))
          (eqTrans (composeFirstEq (functionRecursionStep n g h) argument)
            (eqTrans (Derivation.assoc (functionCode h) state argument)
              (composeSecondEq (recursionViewOnPair f v parameters) (functionCode h)))))

end PRA243.EquationCompiler
