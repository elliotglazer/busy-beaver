module

public import Champion.PRA243.Proof.EquationCompiler.HornEquality

/-!
The compiler's exact finite tuple representation and proof constructors.
A singleton is its coordinate, without a terminal zero. The empty tuple is
zero. The four structural tuple laws and equation-rule consumers use only
actual Horn proof objects, for arbitrary raw numeric component codes.
-/

@[expose] public section
namespace PRA243.EquationCompiler

open PRA243.Horn
open PRA243.StandardPRA (fzero finCase)
set_option autoImplicit false

attribute [local irreducible] compose pairing iterate equal imp

/-- Pack the exact finite coordinate sequence, with no terminal zero. -/
def pack : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => zero
  | 1, a => a fzero
  | n + 2, a => pairing (a fzero) (pack (n + 1) (fun i => a i.succ))

/-- The source projection codes, including the literal right code at arity two. -/
def projection : (n : Nat) → Fin n → Nat
  | 0, i => Fin.elim0 i
  | 1, _ => identity
  | 2, i => finCase left (fun _ => right) i
  | n + 3, i => finCase left (fun j => compose (projection (n + 2) j) right) i

/-- Compile all supplied coordinate equalities to one packed-tuple equality. -/
def packCongruence : (n : Nat) → (a b : Fin n → Nat) →
    (∀ i, Derivation (equal (a i) (b i))) → Derivation (equal (pack n a) (pack n b))
  | 0, _, _, _ => eqRefl zero
  | 1, _, _, h => h fzero
  | n + 2, a, b, h =>
      pairCongruence (h fzero)
        (packCongruence (n + 1) (fun i => a i.succ) (fun i => b i.succ)
          (fun i => h i.succ))

/-- Distribution through the actual source tuple, including its empty case. -/
def packComposition : (n : Nat) → (a : Fin n → Nat) → (v : Nat) →
    Derivation (equal (compose (pack n a) v) (pack n (fun i => compose (a i) v)))
  | 0, _, v => Derivation.zero v
  | 1, a, v => eqRefl (compose (a fzero) v)
  | n + 2, a, v =>
      eqTrans (pairComposition (a fzero) (pack (n + 1) (fun i => a i.succ)) v)
        (pairCongruence (eqRefl (compose (a fzero) v))
          (packComposition (n + 1) (fun i => a i.succ) v))

/-- The exact projection DEF instance for any finite nonempty tuple. -/
def projectionEquation : (n : Nat) → (a : Fin n → Nat) → (i : Fin n) →
    Derivation (equal (compose (projection n i) (pack n a)) (a i))
  | 0, _, i => Fin.elim0 i
  | 1, a, i => by
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      exact leftIdentity (a fzero)
  | 2, a, i => by
      refine Fin.cases ?_ ?_ i
      · exact Derivation.left (a fzero) (a fzero.succ)
      · intro j
        refine Fin.cases ?_ (fun q => Fin.elim0 q) j
        exact Derivation.right (a fzero) (a fzero.succ)
  | n + 3, a, i => by
      refine Fin.cases ?_ ?_ i
      · exact Derivation.left (a fzero) (pack (n + 2) (fun j => a j.succ))
      · intro j
        exact eqTrans (Derivation.assoc (projection (n + 2) j) right (pack (n + 3) a))
          (eqTrans
            (composeSecondEq (Derivation.right (a fzero)
              (pack (n + 2) (fun k => a k.succ))) (projection (n + 2) j))
            (projectionEquation (n + 2) (fun k => a k.succ) j))

/-- Packing every source projection reconstructs the identity for all positive arities. -/
def packEta : (n : Nat) →
    Derivation (equal (pack (n + 1) (projection (n + 1))) identity)
  | 0 => eqRefl identity
  | 1 => eqRefl identity
  | n + 2 =>
      pairCongruence (eqRefl left)
        (eqTrans (eqSymm (packComposition (n + 2) (projection (n + 2)) right))
          (eqTrans (composeFirstEq (packEta (n + 1)) right) (leftIdentity right)))

/-- The source application convention, including a nullary description's bare code. -/
def applyCode : (n : Nat) → Nat → (Fin n → Nat) → Nat
  | 0, f, _ => f
  | n + 1, f, a => compose f (pack (n + 1) a)

/-- The actual CONG rule consumes one earlier compiled proof for each argument. -/
def applicationCongruence : (n : Nat) → (f : Nat) → (a b : Fin n → Nat) →
    (∀ i, Derivation (equal (a i) (b i))) →
    Derivation (equal (applyCode n f a) (applyCode n f b))
  | 0, f, _, _, _ => eqRefl f
  | n + 1, f, a, b, h => composeSecondEq (packCongruence (n + 1) a b h) f

/-- Every zero defining instance has a proof, including arity zero. -/
def zeroDefinition : (n : Nat) → (a : Fin n → Nat) →
    Derivation (equal (applyCode n zero a) zero)
  | 0, _ => eqRefl zero
  | n + 1, a => Derivation.zero (pack (n + 1) a)

/--
The positive-context composition DEF constructor. The actual compiled outer
function, component functions and packed actual argument are supplied as data;
the defining equation itself is constructed, not assumed.
-/
def compositionDefinition (m : Nat) (g : Nat) (fs : Fin (m + 1) → Nat)
    (argument : Nat) :
    Derivation (equal (compose (compose g (pack (m + 1) fs)) argument)
      (applyCode (m + 1) g (fun i => compose (fs i) argument))) :=
  eqTrans (Derivation.assoc g (pack (m + 1) fs) argument)
    (composeSecondEq (packComposition (m + 1) fs argument) g)

end PRA243.EquationCompiler
