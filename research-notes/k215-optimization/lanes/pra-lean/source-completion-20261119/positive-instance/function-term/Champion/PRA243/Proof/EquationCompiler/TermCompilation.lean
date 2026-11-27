module

public import Champion.PRA243.Proof.EquationCompiler.FunctionCodes

/-!
Compilation and simultaneous substitution on the actual frozen term datatype.
Source and target contexts are nonempty, as required by the equation compiler.
Closed frozen terms enter through an explicit one-variable dummy context.
No recursion equation or theorem-shaped compiler assumption is supplied.
-/

@[expose] public section
namespace PRA243.EquationCompiler

open PRA243.Horn
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- Compile a literal frozen term in its nonempty source context. -/
def termCode {k : Nat} : StandardPRA.Term (k + 1) → Nat
  | .var i => projection (k + 1) i
  | .app (k := n) f args => applyCode n (functionCode f) (fun i => termCode (args i))

/-- The source's explicit unused-variable convention for an actual closed term. -/
def closedTermCode (t : StandardPRA.Term 0) : Nat :=
  termCode (t.rename (fun i => Fin.elim0 i) : StandardPRA.Term 1)

/--
Structural substitution for every frozen term and simultaneous substitution.
The proof constructs the equation from tuple laws and actual nullary constancy.
-/
def termSubstitution {k l : Nat} : (t : StandardPRA.Term (k + 1)) →
    (sigma : Fin (k + 1) → StandardPRA.Term (l + 1)) →
    Derivation (equal (termCode (t.subst sigma))
      (compose (termCode t) (pack (k + 1) (fun i => termCode (sigma i)))))
  | .var i, sigma =>
      eqSymm (projectionEquation (k + 1) (fun j => termCode (sigma j)) i)
  | .app (k := 0) f _, sigma =>
      eqSymm (nullaryConstancy f (pack (k + 1) (fun i => termCode (sigma i))))
  | .app (k := n + 1) f args, sigma =>
      let v := pack (k + 1) (fun i => termCode (sigma i))
      eqTrans
        (composeSecondEq
          (packCongruence (n + 1) (fun i => termCode ((args i).subst sigma))
            (fun i => compose (termCode (args i)) v)
            (fun i => termSubstitution (args i) sigma)) (functionCode f))
        (eqTrans
          (composeSecondEq
            (eqSymm (packComposition (n + 1) (fun i => termCode (args i)) v))
            (functionCode f))
          (eqSymm (Derivation.assoc (functionCode f)
            (pack (n + 1) (fun i => termCode (args i))) v)))

/-- Compile the actual source CONG rule with all of its earlier equation proofs. -/
def termCongruence {k n : Nat} (f : StandardPRA.Function n)
    (as bs : Fin n → StandardPRA.Term (k + 1))
    (earlier : ∀ i, Derivation (equal (termCode (as i)) (termCode (bs i)))) :
    Derivation (equal (termCode (.app f as)) (termCode (.app f bs))) :=
  applicationCongruence n (functionCode f) (fun i => termCode (as i))
    (fun i => termCode (bs i)) earlier

/-- Compile SUBST by consuming both term-substitution proofs and the earlier equation. -/
def substituteEquation {k l : Nat} (s t : StandardPRA.Term (k + 1))
    (earlier : Derivation (equal (termCode s) (termCode t)))
    (sigma : Fin (k + 1) → StandardPRA.Term (l + 1)) :
    Derivation (equal (termCode (s.subst sigma)) (termCode (t.subst sigma))) :=
  eqTrans (termSubstitution s sigma)
    (eqTrans (composeFirstEq earlier (pack (k + 1) (fun i => termCode (sigma i))))
      (eqSymm (termSubstitution t sigma)))

/-- The zero defining instance, expressed in the actual frozen term syntax. -/
def zeroInstance {k : Nat} (n : Nat) (args : Fin n → StandardPRA.Term (k + 1)) :
    Derivation (equal (termCode (.app (.zero n) args))
      (termCode (StandardPRA.Term.zero : StandardPRA.Term (k + 1)))) :=
  zeroDefinition n (fun i => termCode (args i))

/-- The projection defining instance for every actual well-typed coordinate. -/
def projectionInstance {k : Nat} : (n : Nat) → (i : Fin n) →
    (args : Fin n → StandardPRA.Term (k + 1)) →
    Derivation (equal (termCode (.app (.proj i) args)) (termCode (args i)))
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, args => projectionEquation (n + 1) (fun j => termCode (args j)) i

/--
Every source composition defining instance, including the exact nullary branch.
The actual descriptions and arguments are data; no defining equation is assumed.
-/
def compositionInstance {k m : Nat} : (n : Nat) →
    (g : StandardPRA.Function (m + 1)) → (fs : Fin (m + 1) → StandardPRA.Function n) →
    (args : Fin n → StandardPRA.Term (k + 1)) →
    Derivation (equal (termCode (.app (.comp g fs) args))
      (termCode (.app g (fun i => .app (fs i) args))))
  | 0, g, fs, _ => nullaryComposition m g fs
  | n + 1, g, fs, args =>
      compositionDefinition m (functionCode g) (fun i => functionCode (fs i))
        (pack (n + 1) (fun i => termCode (args i)))

end PRA243.EquationCompiler
