module
public import Champion.PRA243.Proof.EquationCompiler.Goodstein
public import Champion.PRA243.Proof.EquationCompiler.DefiningEquationInstances

/-! Exact frozen Term substitutions transport the three source Goodstein
premises to the retained Horn rule. Positive and zero parameter arities are
separate actual constructions; the closed base uses a one-variable dummy. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
open PRA243.StandardPRA (finCase fzero)
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- Source base: set the first variable to zero and retain every parameter. -/
def goodsteinBase {n : Nat} : Fin (n + 1) → StandardPRA.Term n :=
  finCase StandardPRA.Term.zero StandardPRA.Term.var

/-- Source successor substitution, with the recursion variable first. -/
def goodsteinStep {n : Nat} : Fin (n + 1) → StandardPRA.Term (n + 1) :=
  finCase (StandardPRA.Term.succ (.var fzero)) (fun i => .var i.succ)

/-- Source update arguments are (index, candidate value, parameters). -/
def goodsteinUpdate {n : Nat} (f : StandardPRA.Term (n + 1)) :
    Fin (n + 2) → StandardPRA.Term (n + 1) :=
  finCase (.var fzero) (finCase f (fun i => .var i.succ))

/-- The closed base embedded into the existing one-variable compiler context. -/
def goodsteinBaseZero : Fin 1 → StandardPRA.Term 1 :=
  finCase StandardPRA.Term.zero (fun i => Fin.elim0 i)

/-- Tail coordinates reconstruct the parameter input, including one parameter. -/
def goodsteinTailContext : (n : Nat) →
    Derivation (equal (pack (n + 1) (fun i => projection (n + 2) i.succ)) right)
  | 0 => eqRefl right
  | n + 1 =>
      eqTrans (eqSymm (packComposition (n + 2) (projection (n + 2)) right))
        (eqTrans (composeFirstEq (packEta (n + 1)) right) (leftIdentity right))

/-- The exact compiled base vector is the retained Horn base input. -/
def goodsteinBaseContext (n : Nat) :
    Derivation (equal
      (pack (n + 2) (fun i => termCode (goodsteinBase (n := n + 1) i))) base) :=
  pairCongruence (eqRefl zero) (packEta n)

/-- The exact compiled successor vector is the retained Horn advance input. -/
def goodsteinStepContext : (n : Nat) →
    Derivation (equal
      (pack (n + 2) (fun i => termCode (goodsteinStep (n := n + 1) i))) advance)
  | 0 => pairCongruence (eqRefl (compose succ left)) (goodsteinTailContext 0)
  | n + 1 => pairCongruence (eqRefl (compose succ left)) (goodsteinTailContext (n + 1))

/-- The exact update vector retains the code of the actual candidate term. -/
def goodsteinUpdateContext : (n : Nat) → (f : StandardPRA.Term (n + 2)) →
    Derivation (equal
      (pack (n + 3) (fun i => termCode (goodsteinUpdate f i)))
      (goodsteinState (termCode f)))
  | 0, f => pairCongruence (eqRefl left)
      (pairCongruence (eqRefl (termCode f)) (goodsteinTailContext 0))
  | n + 1, f => pairCongruence (eqRefl left)
      (pairCongruence (eqRefl (termCode f)) (goodsteinTailContext (n + 1)))

/-- The no-parameter base vector is literally the zero code. -/
def goodsteinBaseContextZero :
    Derivation (equal (pack 1 (fun i => termCode (goodsteinBaseZero i))) zero) :=
  eqRefl zero

/-- The no-parameter successor vector needs the proved, removed identity rule. -/
def goodsteinStepContextZero :
    Derivation (equal (pack 1 (fun i => termCode (goodsteinStep (n := 0) i))) succ) :=
  PRA243.Proof.rightIdentity succ

/-- The two-coordinate no-parameter update has no terminal zero. -/
def goodsteinUpdateContextZero (f : StandardPRA.Term 1) :
    Derivation (equal (pack 2 (fun i => termCode (goodsteinUpdate f i)))
      (pairing identity (termCode f))) :=
  eqRefl (pairing identity (termCode f))

/-- Consume actual structural substitution and the supplied context-vector proof. -/
def goodsteinTermAt {k l : Nat} (t : StandardPRA.Term (k + 1))
    (sigma : Fin (k + 1) → StandardPRA.Term (l + 1)) (code : Nat)
    (packed : Derivation (equal (pack (k + 1) (fun i => termCode (sigma i))) code)) :
    Derivation (equal (termCode (t.subst sigma)) (compose (termCode t) code)) :=
  eqTrans (termSubstitution t sigma) (composeSecondEq packed (termCode t))

/-- Positive-parameter source induction consumes its three actual earlier proofs. -/
def termGoodstein {n : Nat} (f g : StandardPRA.Term (n + 2))
    (w : StandardPRA.Term (n + 3))
    (sameBase : Derivation (equal (termCode (f.subst goodsteinBase))
      (termCode (g.subst goodsteinBase))))
    (leftStep : Derivation (equal (termCode (f.subst goodsteinStep))
      (termCode (w.subst (goodsteinUpdate f)))))
    (rightStep : Derivation (equal (termCode (w.subst (goodsteinUpdate g)))
      (termCode (g.subst goodsteinStep)))) :
    Derivation (equal (termCode f) (termCode g)) :=
  rawGoodstein (termCode f) (termCode g) (termCode w)
    (eqTrans (eqSymm (goodsteinTermAt f goodsteinBase base (goodsteinBaseContext n)))
      (eqTrans sameBase (goodsteinTermAt g goodsteinBase base (goodsteinBaseContext n))))
    (eqTrans (eqSymm (goodsteinTermAt f goodsteinStep advance (goodsteinStepContext n)))
      (eqTrans leftStep (goodsteinTermAt w (goodsteinUpdate f)
        (goodsteinState (termCode f)) (goodsteinUpdateContext n f))))
    (eqTrans (eqSymm (goodsteinTermAt w (goodsteinUpdate g)
        (goodsteinState (termCode g)) (goodsteinUpdateContext n g)))
      (eqTrans rightStep (goodsteinTermAt g goodsteinStep advance (goodsteinStepContext n))))

/-- No-parameter source induction consumes the closed base in its dummy context. -/
def termGoodsteinZero (f g : StandardPRA.Term 1) (w : StandardPRA.Term 2)
    (sameBase : Derivation (equal (termCode (f.subst goodsteinBaseZero))
      (termCode (g.subst goodsteinBaseZero))))
    (leftStep : Derivation (equal (termCode (f.subst goodsteinStep))
      (termCode (w.subst (goodsteinUpdate f)))))
    (rightStep : Derivation (equal (termCode (w.subst (goodsteinUpdate g)))
      (termCode (g.subst goodsteinStep)))) :
    Derivation (equal (termCode f) (termCode g)) :=
  rawGoodsteinZero (termCode f) (termCode g) (termCode w)
    (eqTrans (eqSymm (goodsteinTermAt f goodsteinBaseZero zero goodsteinBaseContextZero))
      (eqTrans sameBase (goodsteinTermAt g goodsteinBaseZero zero goodsteinBaseContextZero)))
    (eqTrans (eqSymm (goodsteinTermAt f goodsteinStep succ goodsteinStepContextZero))
      (eqTrans leftStep (goodsteinTermAt w (goodsteinUpdate f)
        (pairing identity (termCode f)) (goodsteinUpdateContextZero f))))
    (eqTrans (eqSymm (goodsteinTermAt w (goodsteinUpdate g)
        (pairing identity (termCode g)) (goodsteinUpdateContextZero g)))
      (eqTrans rightStep (goodsteinTermAt g goodsteinStep succ goodsteinStepContextZero)))

end PRA243.EquationCompiler
