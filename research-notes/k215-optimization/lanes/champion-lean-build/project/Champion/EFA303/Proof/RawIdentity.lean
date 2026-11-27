module
public import Champion.EFA303.Meaning
import M6.Source.Enumeration

/-!
Total raw-term substitution of atomic J25 by the composite identity P(5,9).
Source: identity25-raw-translation-source-proof.txt, Sections 2 and 3.
Every residue-one atom other than 25 is retained. The explicit zero branch
handles C(0,0)=0 before recursive decoding; this is not formula translation.
-/

@[expose] public section
namespace EFA303.Proof.RawIdentity
open Calculus
open M6.Source.Cantor

private theorem children_lt (n : Nat) (hn : n ≠ 0) :
    (decode (n / 4)).1 < n ∧ (decode (n / 4)).2 < n := by
  have hd := M6.Source.Enumeration.decode_bounds (n / 4)
  have hdiv : n / 4 < n := by omega
  exact ⟨Nat.lt_of_le_of_lt hd.1 hdiv, Nat.lt_of_le_of_lt hd.2 hdiv⟩

/-- Replace only the term atom 25 and recurse through every raw constructor. -/
def termMap (n : Nat) : Nat :=
  if hz : n = 0 then 0
  else
    let d := decode (n / 4)
    match hr : n % 4 with
    | 0 => comp (termMap d.1) (termMap d.2)
    | 1 => if n = 25 then pairCode 5 9 else n
    | 2 => sumCode (termMap d.1) (termMap d.2)
    | 3 => pairCode (termMap d.1) (termMap d.2)
    | k + 4 => False.elim (by
        have hm : n % 4 < 4 := Nat.mod_lt n (by decide)
        omega)
termination_by n
decreasing_by
  all_goals
    first
    | exact (children_lt n hz).1
    | exact (children_lt n hz).2

/-- The only self-alias is resolved before decoding a composite. -/
theorem termMap_zero : termMap 0 = 0 := by
  rw [termMap]
  exact dite_eq_left rfl

/-- All residue-one atoms use exactly the stated identity substitution. -/
theorem termMap_atom (n : Nat) (hn : n % 4 = 1) :
    termMap n = if n = 25 then pairCode 5 9 else n := by
  have hz : n ≠ 0 := by omega
  rw [termMap]
  simp only [dite_eq_right hz]
  split
  all_goals
    first
    | exact False.elim (by omega)
    | rfl

/-- No unused residue-one atom is mapped to an arbitrary default. -/
theorem termMap_fixed_atom (n : Nat) (hn : n % 4 = 1) (hne : n ≠ 25) :
    termMap n = n := by
  rw [termMap_atom n hn, ite_eq_right hne]

/-- The new primitive identity is mapped to the exact old numeric code459. -/
theorem termMap_identity : termMap 25 = 459 :=
  termMap_atom 25 (by decide)

/-- Composition is preserved even when both operands are zero. -/
theorem termMap_comp (a b : Nat) :
    termMap (comp a b) = comp (termMap a) (termMap b) := by
  by_cases hz : comp a b = 0
  · have hp : pair a b = 0 := by
      unfold comp at hz
      omega
    obtain ⟨ha, hb⟩ := (pair_zero_iff a b).mp hp
    subst a
    subst b
    change termMap 0 = comp (termMap 0) (termMap 0)
    rw [termMap_zero]
    exact hz.symm
  · have hm : comp a b % 4 = 0 := by unfold comp; omega
    have hd : comp a b / 4 = pair a b := by unfold comp; omega
    rw [termMap]
    simp only [dite_eq_right hz, hd, decode_pair]
    split
    all_goals
      first
      | exact False.elim (by omega)
      | rfl

/-- Pairing is preserved for all raw numeric operands. -/
theorem termMap_pair (a b : Nat) :
    termMap (pairCode a b) = pairCode (termMap a) (termMap b) := by
  have hz : pairCode a b ≠ 0 := by unfold pairCode; omega
  have hm : pairCode a b % 4 = 3 := by unfold pairCode; omega
  have hd : pairCode a b / 4 = pair a b := by unfold pairCode; omega
  rw [termMap]
  simp only [dite_eq_right hz, hd, decode_pair]
  split
  all_goals
    first
    | exact False.elim (by omega)
    | rfl

/-- Bounded summation is preserved for all raw numeric operands. -/
theorem termMap_sum (a b : Nat) :
    termMap (sumCode a b) = sumCode (termMap a) (termMap b) := by
  have hz : sumCode a b ≠ 0 := by unfold sumCode; omega
  have hm : sumCode a b % 4 = 2 := by unfold sumCode; omega
  have hd : sumCode a b / 4 = pair a b := by unfold sumCode; omega
  rw [termMap]
  simp only [dite_eq_right hz, hd, decode_pair]
  split
  all_goals
    first
    | exact False.elim (by omega)
    | rfl

/-- The old composite identity is itself fixed by the substitution. -/
theorem termMap_old_identity : termMap (pairCode 5 9) = pairCode 5 9 := by
  rw [termMap_pair,
    termMap_fixed_atom 5 (by decide) (by decide),
    termMap_fixed_atom 9 (by decide) (by decide)]

end EFA303.Proof.RawIdentity
