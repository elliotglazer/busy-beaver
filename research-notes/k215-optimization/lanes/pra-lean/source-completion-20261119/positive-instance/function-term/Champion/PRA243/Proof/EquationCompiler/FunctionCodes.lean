module

public import Champion.PRA243.Proof.EquationCompiler.PackedTuples

/-!
The exact source compiler on the frozen primitive-recursive descriptions.
The nullary composition suffix and parameter-free recursion adapter are literal
source syntax. Their values are never computed by a universal evaluator.
Recursion equations are separate proof obligations, not hypotheses of this file.
-/

@[expose] public section
namespace PRA243.EquationCompiler

open PRA243.Horn
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- The source's ordinary recursion code from its fixed iteration construction. -/
def rawRecCode (g h : Nat) : Nat :=
  compose (compose left right)
    (iterate (pairing zero (pairing g identity))
      (pairing (compose succ left) (pairing h (compose right right))))

/-- Compile every constructor of the actual frozen finite function description. -/
def functionCode : {n : Nat} → StandardPRA.Function n → Nat
  | _, .zero _ => zero
  | _, .succ => succ
  | n, .proj i => projection n i
  | n, .comp (m := m) g fs =>
      let raw := compose (functionCode g) (pack (m + 1) (fun i => functionCode (fs i)))
      match n with
      | 0 => compose raw zero
      | _ + 1 => raw
  | _, .primRec (n := n) g h =>
      match n with
      | 0 =>
          compose
            (rawRecCode (functionCode g)
              (compose (functionCode h) (pairing left (compose left right))))
            (pairing identity zero)
      | _ + 1 => rawRecCode (functionCode g) (functionCode h)

/--
Every actual arity-zero description ignores a supplied raw argument.
The proof uses its source syntax, including the suffix on nullary Comp.
-/
def nullaryConstancy : (f : StandardPRA.Function 0) → (v : Nat) →
    Derivation (equal (compose (functionCode f) v) (functionCode f))
  | .zero _, v => Derivation.zero v
  | .proj i, _ => Fin.elim0 i
  | .comp (m := m) g fs, v =>
      let raw := compose (functionCode g) (pack (m + 1) (fun i => functionCode (fs i)))
      eqTrans (Derivation.assoc raw zero v) (composeSecondEq (Derivation.zero v) raw)

/--
The actual nullary composition defining equation. Its final zero suffix is
removed using distribution and the proved constancy of each actual component.
-/
def nullaryComposition (m : Nat) (g : StandardPRA.Function (m + 1))
    (fs : Fin (m + 1) → StandardPRA.Function 0) :
    Derivation (equal (functionCode (.comp g fs))
      (compose (functionCode g) (pack (m + 1) (fun i => functionCode (fs i))))) :=
  eqTrans
    (Derivation.assoc (functionCode g) (pack (m + 1) (fun i => functionCode (fs i))) zero)
    (eqTrans
      (composeSecondEq (packComposition (m + 1) (fun i => functionCode (fs i)) zero)
        (functionCode g))
      (composeSecondEq
        (packCongruence (m + 1) (fun i => compose (functionCode (fs i)) zero)
          (fun i => functionCode (fs i)) (fun i => nullaryConstancy (fs i) zero))
        (functionCode g)))

end PRA243.EquationCompiler
