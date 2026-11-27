module
public import Champion.EFA303.Proof.FoundationFreeRewriteComparison

/-!
Consumers at the exact previous preparedSubstitution value, and an actual finite
instantiation theorem for arbitrary Foundation formula/term readback. These are
source-only helpers, not new frozen endpoints or an LK reflection claim.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- The requested comparison has the exact prior prepared output on the left
and the literal Foundation rewriting map on the right. -/
def preparedSubstitution_freeRewrite {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : FTerm n)
    (boundFresh : ∀ i, names i ≠ x) :
    Derivation (.imp (preparedSubstitution names φ x (readTerm names u)).val
      (readFormula names (Semiformula.rewAux
        (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)) φ))) ×
    Derivation (.imp
      (readFormula names (Semiformula.rewAux
        (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)) φ))
      (preparedSubstitution names φ x (readTerm names u)).val) := by
  simpa only [freeRewrite, normalSubstResult_eq_prepared] using
    normalSubst_readFormula_freeRewrite names φ x u
      (φ.fvarList ++ Matrix.toList names) boundFresh

/-- At the actual proposition arity there is no retained-label side condition. -/
def preparedSubstitution_freeRewrite_empty (φ : FFormula 0) (x : Nat) (u : FTerm 0) :
    Derivation (.imp (preparedSubstitution Fin.elim0 φ x (readTerm Fin.elim0 u)).val
      (readFormula Fin.elim0 (Semiformula.rewAux
        (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)) φ))) ×
    Derivation (.imp
      (readFormula Fin.elim0 (Semiformula.rewAux
        (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)) φ))
      (preparedSubstitution Fin.elim0 φ x (readTerm Fin.elim0 u)).val) :=
  preparedSubstitution_freeRewrite Fin.elim0 φ x u (fun i => Fin.elim0 i)

/-- A proof of the actual prepared output yields a proof of the exact rewritten
Foundation readback by the frozen minor-first MP rule. -/
def freeRewriteReadback_of_prepared {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : FTerm n) (boundFresh : ∀ i, names i ≠ x)
    (p : Derivation (preparedSubstitution names φ x (readTerm names u)).val) :
    Derivation (readFormula names (Semiformula.rewAux (freeRewrite x u) φ)) :=
  Derivation.mp p (preparedSubstitution_freeRewrite names φ x u boundFresh).1

/-- The reverse direction also consumes the exact finite comparison. -/
def prepared_of_freeRewriteReadback {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : FTerm n) (boundFresh : ∀ i, names i ≠ x)
    (p : Derivation (readFormula names (Semiformula.rewAux (freeRewrite x u) φ))) :
    Derivation (preparedSubstitution names φ x (readTerm names u)).val :=
  Derivation.mp p (preparedSubstitution_freeRewrite names φ x u boundFresh).2

/-- Actual finite instantiation from the raw named universal readback. Internal
binder normalization, actual substitution success and the full free rewrite
comparison are all produced here, with no input derivation or capture oracle. -/
def instantiateReadback_freeRewrite {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : FTerm n) (reserve : List Nat)
    (boundFresh : ∀ i, names i ≠ x) :
    Derivation (.imp (.all x (readFormula names φ))
      (readFormula names (Semiformula.rewAux (freeRewrite x u) φ))) :=
  let a := readFormula names φ
  let replacement := readTerm names u
  let normal := normalize a (normalSubstForbidden x replacement reserve)
  let result := normalSubstResult a x replacement reserve
  let normalized : Derivation (.imp (.all x a) (.all x normal.result)) :=
    allCongr x a normal.result normal.forward
  let instantiated : Derivation (.imp (.all x normal.result) result.val) :=
    Derivation.instantiate x normal.result result.val replacement result.property
  compose normalized (compose instantiated
    (normalSubst_readFormula_freeRewrite names φ x u reserve boundFresh).1)

/-- An actual universal theorem is specialized to the exact Foundation rewrite
using the new finite instantiation proof and frozen MP. -/
def specializeReadback_freeRewrite {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : FTerm n) (reserve : List Nat)
    (boundFresh : ∀ i, names i ≠ x) (p : Derivation (.all x (readFormula names φ))) :
    Derivation (readFormula names (Semiformula.rewAux (freeRewrite x u) φ)) :=
  Derivation.mp p (instantiateReadback_freeRewrite names φ x u reserve boundFresh)

end EFA1.FoundationSyntax