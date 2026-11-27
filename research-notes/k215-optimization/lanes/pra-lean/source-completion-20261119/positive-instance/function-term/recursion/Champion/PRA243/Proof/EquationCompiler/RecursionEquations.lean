module
public import Champion.PRA243.Proof.EquationCompiler.FunctionCodes

/-! Uniform recursion equations from the retained iteration schemas.
The coordinate invariants are proved by two applications of iteration
uniqueness, not assumed as correctness certificates. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- The exact initial state of the existing raw recursion code. -/
def recInitial (g : Nat) : Nat := pairing zero (pairing g identity)

/-- The exact transition of the existing raw recursion code. -/
def recTransition (h : Nat) : Nat :=
  pairing (compose succ left) (pairing h (compose right right))

/-- The actual iterator inside rawRecCode, with arbitrary raw parameters. -/
def recState (g h : Nat) : Nat := iterate (recInitial g) (recTransition h)

/-- The middle component of the source's three-coordinate state. -/
def middleProjection (a b c : Nat) :
    Derivation (equal (compose (compose left right) (pairing a (pairing b c))) b) :=
  eqTrans (Derivation.assoc left right (pairing a (pairing b c)))
    (eqTrans (composeSecondEq (Derivation.right a (pairing b c)) left)
      (Derivation.left b c))

/-- The final component of the same state, with no terminal zero. -/
def lastProjection (a b c : Nat) :
    Derivation (equal (compose (compose right right) (pairing a (pairing b c))) c) :=
  eqTrans (Derivation.assoc right right (pairing a (pairing b c)))
    (eqTrans (composeSecondEq (Derivation.right a (pairing b c)) right)
      (Derivation.right b c))

/-- The iteration index equals the original first coordinate. -/
def recIndexInvariant (g h : Nat) :
    Derivation (equal (compose left (recState g h)) left) := by
  let state := recState g h
  let index := compose left state
  have ib : Derivation (equal (compose index base) zero) :=
    eqTrans (Derivation.assoc left state base)
      (eqTrans (composeSecondEq (Derivation.iterBase (recInitial g) (recTransition h)) left)
        (Derivation.left zero (pairing g identity)))
  have istep : Derivation (equal (compose index advance) (compose succ index)) :=
    eqTrans (Derivation.assoc left state advance)
      (eqTrans (composeSecondEq (Derivation.iterStep (recInitial g) (recTransition h)) left)
        (eqTrans (eqSymm (Derivation.assoc left (recTransition h) state))
          (eqTrans
            (composeFirstEq (Derivation.left (compose succ left)
              (pairing h (compose right right))) state)
            (Derivation.assoc succ left state))))
  have iunique : Derivation (equal index (iterate zero succ)) :=
    Derivation.mp istep (Derivation.mp ib (Derivation.iterUnique index zero succ))
  have lunique : Derivation (equal left (iterate zero succ)) :=
    Derivation.mp (Derivation.left (compose succ left) right)
      (Derivation.mp (Derivation.left zero identity) (Derivation.iterUnique left zero succ))
  exact eqTrans iunique (eqSymm lunique)

/-- The carried parameter tuple equals the original final coordinate. -/
def recParameterInvariant (g h : Nat) :
    Derivation (equal (compose (compose right right) (recState g h)) right) := by
  let state := recState g h
  let rr := compose right right
  let parameter := compose rr state
  have pb : Derivation (equal (compose parameter base) identity) :=
    eqTrans (Derivation.assoc rr state base)
      (eqTrans (composeSecondEq (Derivation.iterBase (recInitial g) (recTransition h)) rr)
        (lastProjection zero g identity))
  have ps : Derivation (equal (compose parameter advance) (compose identity parameter)) :=
    eqTrans (Derivation.assoc rr state advance)
      (eqTrans (composeSecondEq (Derivation.iterStep (recInitial g) (recTransition h)) rr)
        (eqTrans (eqSymm (Derivation.assoc rr (recTransition h) state))
          (eqTrans (composeFirstEq (lastProjection (compose succ left) h rr) state)
            (eqSymm (leftIdentity parameter)))))
  have punique : Derivation (equal parameter (iterate identity identity)) :=
    Derivation.mp ps
      (Derivation.mp pb (Derivation.iterUnique parameter identity identity))
  have rs : Derivation (equal (compose right advance) (compose identity right)) :=
    eqTrans (Derivation.right (compose succ left) right) (eqSymm (leftIdentity right))
  have runique : Derivation (equal right (iterate identity identity)) :=
    Derivation.mp rs
      (Derivation.mp (Derivation.right zero identity) (Derivation.iterUnique right identity identity))
  exact eqTrans punique (eqSymm runique)

/-- Both proved invariants reconstruct the actual iterator state. -/
def recStateReconstruction (g h : Nat) :
    Derivation (equal (recState g h) (pairing left (pairing (rawRecCode g h) right))) := by
  let state := recState g h
  exact eqTrans (eqSymm (pairEta state))
    (eqTrans
      (pairCongruence (eqRefl (compose left state)) (eqSymm (pairEta (compose right state))))
      (pairCongruence (recIndexInvariant g h)
        (pairCongruence (eqSymm (Derivation.assoc left right state))
          (eqTrans (eqSymm (Derivation.assoc right right state))
            (recParameterInvariant g h)))))

/-- The raw REC0 equation is produced directly from iterBase and projection. -/
def rawRecursionBase (g h : Nat) :
    Derivation (equal (compose (rawRecCode g h) base) g) :=
  eqTrans (Derivation.assoc (compose left right) (recState g h) base)
    (eqTrans
      (composeSecondEq (Derivation.iterBase (recInitial g) (recTransition h)) (compose left right))
      (middleProjection zero g identity))

/-- The raw RECS equation consumes the reconstructed state and iterStep. -/
def rawRecursionStep (g h : Nat) :
    Derivation (equal (compose (rawRecCode g h) advance)
      (compose h (pairing left (pairing (rawRecCode g h) right)))) :=
  eqTrans (Derivation.assoc (compose left right) (recState g h) advance)
    (eqTrans
      (composeSecondEq (Derivation.iterStep (recInitial g) (recTransition h)) (compose left right))
      (eqTrans (eqSymm (Derivation.assoc (compose left right) (recTransition h) (recState g h)))
        (eqTrans
          (composeFirstEq (middleProjection (compose succ left) h (compose right right)) (recState g h))
          (composeSecondEq (recStateReconstruction g h) h))))

/-- Actual positive-parameter Function syntax consumes the proved raw base law. -/
def functionRecursionBase (n : Nat) (g : StandardPRA.Function (n + 1))
    (h : StandardPRA.Function (n + 1 + 2)) :
    Derivation (equal (compose (functionCode (.primRec g h)) base) (functionCode g)) :=
  rawRecursionBase (functionCode g) (functionCode h)

/-- Actual positive-parameter Function syntax consumes the proved raw step law. -/
def functionRecursionStep (n : Nat) (g : StandardPRA.Function (n + 1))
    (h : StandardPRA.Function (n + 1 + 2)) :
    Derivation (equal (compose (functionCode (.primRec g h)) advance)
      (compose (functionCode h) (pairing left (pairing (functionCode (.primRec g h)) right)))) :=
  rawRecursionStep (functionCode g) (functionCode h)

end PRA243.EquationCompiler
