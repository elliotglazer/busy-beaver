module
public import Champion.EFA303.Proof.FormulaRenamingInverse

/-!
Actual finite named-calculus derivations for fresh bound-variable renaming.
Source: review/efa1-alpha-substitution-source.txt, section 3, ALPHA.
Each direction uses the exact instantiate, generalize, exportImp and mp rules.
-/

public section
namespace EFA1.Proof.NamedAlpha
open EFA1.Syntax

private theorem not_free_outer (i x : Nat) (a : Formula)
    (h : x ∉ freeVars a) : x ∉ freeVars (.all i a) :=
  fun hx => h (List.mem_filter.mp hx).1

/-- The forward alpha proof consumes the actual successful substitution witness. -/
def alphaForward (a b : Formula) (x y : Nat)
    (fresh : y ∉ formulaNames a) (success : subst? a x (.var y) = some b) :
    Derivation (.imp (.all x a) (.all y b)) :=
  let specialized : Derivation (.imp (.all x a) b) :=
    Derivation.instantiate x a b (.var y) success
  let quantified : Derivation (.all y (.imp (.all x a) b)) :=
    Derivation.generalize y specialized
  let admissible : y ∉ freeVars (.all x a) :=
    not_free_outer x y a (not_free_of_not_mem_formulaNames a y fresh)
  Derivation.mp quantified (Derivation.exportImp y (.all x a) b admissible)

/-- The reverse alpha proof uses proved BACK and FRESH, with no extra premise. -/
def alphaBackward (a b : Formula) (x y : Nat) (hne : x ≠ y)
    (fresh : y ∉ formulaNames a) (success : subst? a x (.var y) = some b) :
    Derivation (.imp (.all y b) (.all x a)) :=
  let reverse : subst? b y (.var x) = some a :=
    subst_var_inverse_of_fresh a b x y fresh success
  let specialized : Derivation (.imp (.all y b) a) :=
    Derivation.instantiate y b a (.var x) reverse
  let quantified : Derivation (.all x (.imp (.all y b) a)) :=
    Derivation.generalize x specialized
  let admissible : x ∉ freeVars (.all y b) :=
    not_free_outer y x b (not_free_of_subst_var a b x y hne success)
  Derivation.mp quantified (Derivation.exportImp x (.all y b) a admissible)

/-- Fresh renaming supplies its result, both exact substitution witnesses and both proofs. -/
theorem exists_alpha (a : Formula) (x y : Nat) (hne : x ≠ y)
    (fresh : y ∉ formulaNames a) :
    ∃ b : Formula, subst? a x (.var y) = some b ∧
      subst? b y (.var x) = some a ∧
      Nonempty (Derivation (.imp (.all x a) (.all y b))) ∧
      Nonempty (Derivation (.imp (.all y b) (.all x a))) := by
  obtain ⟨b, success, reverse, _, _⟩ := exists_subst_var_inverse a x y hne fresh
  exact ⟨b, success, reverse, ⟨alphaForward a b x y fresh success⟩,
    ⟨alphaBackward a b x y hne fresh success⟩⟩

end EFA1.Proof.NamedAlpha
