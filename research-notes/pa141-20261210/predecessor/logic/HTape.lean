-- Adapted for the joint 147-state calculus, December 2026.
module

public import HComplete
public import FactorSyntax

/-!
# External proof-predicate equivalences for Joint 147

Each native theorem has a literal arithmetic translation with a Hilbert proof.
The transfer of the native logical and selection axioms here uses completeness.
This is a Lean theorem on proof predicates, with no extraction of a primitive
recursive algorithm for the axiom cases.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

theorem interpret {c : Nat} (d : CGB2Proof c) : Proof (arithCode c) :=
  Hilb.complete (fun _ h ρ => arithCode_valid h d ρ)

/-- The two native inference rules are literally the arithmetic inference rules
    after translating each label by a fixed shift. -/
theorem compile {c : Nat} (d : CGB2Proof c) : Proof (arithCode c) := by
  induction d with
  | ax0 =>
    rw [arithCode,Native.read_zero,FOFormula.top,formal,formal]
    exact (Hilb.D.identity _).nil
  | axA16 a d h => exact interpret (.axA16 a d h)
  | axA7 a d h u k => exact interpret (.axA7 a d h u k)
  | axG a d h k l => exact interpret (.axG a d h k l)
  | mp _ _ ih ik => rw [arithCode_I] at ih; exact .mp ih ik
  | gen _ _ ih => rw [arithCode_Q]; exact .gen _ ih

theorem refutation (h : CGB2Inconsistent) : Proof .bot := by
  have d := compile h; rwa [arithCode_F] at d

theorem native_iff : CGB2Inconsistent ↔ Proof .bot :=
  ⟨refutation,fun d => Vault.refute (One.refutation (set_refutation_of_pa_refutation d))⟩

theorem set_iff : ND One.SetAx [] .bot ↔ Proof .bot :=
  ⟨fun h => refutation (Vault.refute (One.refutation h)),set_refutation_of_pa_refutation⟩

#print axioms compile
#print axioms native_iff
#print axioms set_iff
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
