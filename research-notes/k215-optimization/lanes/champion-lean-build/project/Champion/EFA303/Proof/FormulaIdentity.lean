module
public import Champion.EFA303.Proof.RawIdentity
import M6.Source.Enumeration

/-!
Formula-mode translation paired with the raw J25-to-I459 term substitution.
Source: identity25-raw-translation-source-proof.txt, Sections 5 and 6.
Equality operands use termMap, implication children use formulaMap, and
formula atoms of residues one and two remain unchanged.
-/

@[expose] public section
namespace EFA303.Proof.FormulaIdentity
open Calculus
open M6.Source.Cantor
open RawIdentity

private theorem children_lt (n : Nat) (hn : n ≠ 0) :
    (decode (n / 4)).1 < n ∧ (decode (n / 4)).2 < n := by
  have hd := M6.Source.Enumeration.decode_bounds (n / 4)
  have hdiv : n / 4 < n := by omega
  exact ⟨Nat.lt_of_le_of_lt hd.1 hdiv, Nat.lt_of_le_of_lt hd.2 hdiv⟩

/-- The total formula translation, distinguished from translation of term codes. -/
def formulaMap (n : Nat) : Nat :=
  if hz : n = 0 then 0
  else
    let d := decode (n / 4)
    match hr : n % 4 with
    | 0 => imp (formulaMap d.1) (formulaMap d.2)
    | 1 => n
    | 2 => n
    | 3 => eqCode (termMap d.1) (termMap d.2)
    | k + 4 => False.elim (by
        have hm : n % 4 < 4 := Nat.mod_lt n (by decide)
        omega)
termination_by n
decreasing_by
  all_goals
    first
    | exact (children_lt n hz).1
    | exact (children_lt n hz).2

/-- Formula zero is fixed, including its implication self-alias. -/
theorem formulaMap_zero : formulaMap 0 = 0 := by
  rw [formulaMap]
  exact dite_eq_left rfl

/-- Every formula atom of residue one or two remains unchanged. -/
theorem formulaMap_fixed_atom (n : Nat) (hn : n % 4 = 1 ∨ n % 4 = 2) :
    formulaMap n = n := by
  have hz : n ≠ 0 := by omega
  rw [formulaMap]
  simp only [dite_eq_right hz]
  split
  all_goals
    first
    | exact False.elim (by omega)
    | rfl

/-- Implication commutes with the formula map for arbitrary numeric children. -/
theorem formulaMap_imp (a b : Nat) :
    formulaMap (imp a b) = imp (formulaMap a) (formulaMap b) := by
  by_cases hz : imp a b = 0
  · have hp : pair a b = 0 := by
      unfold imp at hz
      omega
    obtain ⟨ha, hb⟩ := (pair_zero_iff a b).mp hp
    subst a
    subst b
    change formulaMap 0 = imp (formulaMap 0) (formulaMap 0)
    rw [formulaMap_zero]
    exact hz.symm
  · have hm : imp a b % 4 = 0 := by unfold imp; omega
    have hd : imp a b / 4 = pair a b := by unfold imp; omega
    rw [formulaMap]
    simp only [dite_eq_right hz, hd, decode_pair]
    split
    all_goals
      first
      | exact False.elim (by omega)
      | rfl

/-- Equality translates its operands as terms, including the term atom25. -/
theorem formulaMap_equal (a b : Nat) :
    formulaMap (eqCode a b) = eqCode (termMap a) (termMap b) := by
  have hz : eqCode a b ≠ 0 := by unfold eqCode; omega
  have hm : eqCode a b % 4 = 3 := by unfold eqCode; omega
  have hd : eqCode a b / 4 = pair a b := by unfold eqCode; omega
  rw [formulaMap]
  simp only [dite_eq_right hz, hd, decode_pair]
  split
  all_goals
    first
    | exact False.elim (by omega)
    | rfl

/-- The terminal target formula1 is fixed. -/
theorem formulaMap_one : formulaMap 1 = 1 :=
  formulaMap_fixed_atom 1 (by decide)

/-- The exact dummy formula2 is fixed, not decoded as a SUM term. -/
theorem formulaMap_two : formulaMap 2 = 2 :=
  formulaMap_fixed_atom 2 (by decide)

/-- Formula25 is fixed even though term25 is replaced by459. -/
theorem formulaMap_identity_atom : formulaMap 25 = 25 :=
  formulaMap_fixed_atom 25 (by decide)

/-- The exact equality premise of the terminal bridge is fixed. -/
theorem formulaMap_goal : formulaMap 59 = 59 := by
  change formulaMap (eqCode 0 (comp 1 0)) = eqCode 0 (comp 1 0)
  rw [formulaMap_equal, termMap_comp, termMap_zero,
    termMap_fixed_atom 1 (by decide) (by decide)]

/-- The entire literal bridge formula is fixed. -/
theorem formulaMap_bridge : formulaMap 7324 = 7324 := by
  change formulaMap (imp 59 1) = imp 59 1
  rw [formulaMap_imp, formulaMap_goal, formulaMap_one]

end EFA303.Proof.FormulaIdentity
