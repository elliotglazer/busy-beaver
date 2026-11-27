module
public import Champion.EFA303.Proof.FoundationFormulaNegation

/-!
Actual implication and MP consumers of the arbitrary-formula NNF comparison.
No source formula is restricted to the named encoder's image.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiformula)
open EFA1.Proof.NamedContextCongruence

/-- Readback of Foundation's actual NNF implication is provably equivalent to
the literal frozen named implication, for arbitrary source and target formulas. -/
def readFormula_imp {n : Nat} (names : Fin n → Nat) (φ ψ : FFormula n) :
    Derivation (.imp (readFormula names (.or (Semiformula.neg φ) ψ))
      (.imp (readFormula names φ) (readFormula names ψ))) ×
    Derivation (.imp (.imp (readFormula names φ) (readFormula names ψ))
      (readFormula names (.or (Semiformula.neg φ) ψ))) :=
  let A := readFormula names φ
  let B := readFormula names ψ
  let R := readFormula names (Semiformula.neg φ)
  let h := readFormula_neg names φ
  let forwardAntecedent : Derivation (.imp A (EFA1.neg R)) :=
    compose (doubleNegIntro A) (negateImplication h.1)
  let backwardAntecedent : Derivation (.imp (EFA1.neg R) A) :=
    compose (negateImplication h.2) (Derivation.dne A)
  ⟨impCongr (EFA1.neg R) A B B forwardAntecedent (identity B),
    impCongr A (EFA1.neg R) B B backwardAntecedent (identity B)⟩

/-- Actual finite MP after converting the actual Foundation implication
readback. Both inputs are ordinary proofs of the displayed formulas. -/
def readFormula_mp {n : Nat} (names : Fin n → Nat) (φ ψ : FFormula n)
    (minor : Derivation (readFormula names φ))
    (major : Derivation (readFormula names (.or (Semiformula.neg φ) ψ))) :
    Derivation (readFormula names ψ) :=
  Derivation.mp minor (Derivation.mp major (readFormula_imp names φ ψ).1)

/-- Conversely, a literal named implication theorem is transported into the
readback of Foundation's actual NNF implication. -/
def readbackOfImplication {n : Nat} (names : Fin n → Nat) (φ ψ : FFormula n)
    (p : Derivation (.imp (readFormula names φ) (readFormula names ψ))) :
    Derivation (readFormula names (.or (Semiformula.neg φ) ψ)) :=
  Derivation.mp p (readFormula_imp names φ ψ).2

/-- A real whole-formula encoder consumer: implication is compared logically,
without claiming the false general syntactic roundtrip. -/
def read_encodeFormula_imp (stack : List Nat) (a b : Formula) :
    Derivation (.imp (readFormula stack.get (encodeFormula stack (.imp a b)))
      (.imp (readFormula stack.get (encodeFormula stack a))
        (readFormula stack.get (encodeFormula stack b)))) ×
    Derivation (.imp
      (.imp (readFormula stack.get (encodeFormula stack a))
        (readFormula stack.get (encodeFormula stack b)))
      (readFormula stack.get (encodeFormula stack (.imp a b)))) :=
  readFormula_imp stack.get (encodeFormula stack a) (encodeFormula stack b)

end EFA1.FoundationSyntax
