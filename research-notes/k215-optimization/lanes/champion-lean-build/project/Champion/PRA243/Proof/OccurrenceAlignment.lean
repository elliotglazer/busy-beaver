module

public import Champion.PRA243.Proof.ContextExpansion
public import Init.Data.List.Perm

/-!
Constructive first-occurrence selection and permutation transport of typed
finite expansion contexts. Permutation proofs justify membership and erasure;
the data recursion is on contexts and target lists, never on List.Perm.
-/

@[expose] public section

namespace PRA243.Herbrand.ContextExpansion

open FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

/-- Select the first matching occurrence, leaving every other expansion intact. -/
def select (A : Proposition L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (h : A ∈ xs) :
    Expansion L A × ContextExpansion L (xs.erase A) := by
  cases e with
  | nil => exact False.elim (List.not_mem_nil h)
  | @cons B ys head tail =>
      by_cases hAB : A = B
      · subst B
        simpa only [List.erase_cons_head] using (head, tail)
      · have ht : A ∈ ys := (List.mem_cons.mp h).resolve_left hAB
        let picked := select A tail ht
        have herase : (B :: ys).erase A = B :: ys.erase A :=
          List.erase_cons_tail (by simpa only [beq_iff_eq] using Ne.symm hAB)
        rw [herase]
        exact (picked.1, ContextExpansion.cons head picked.2)
termination_by structural e

/-- Transport of the remainder's list index preserves a selected pair's reading. -/
private theorem selected_mpr_holds {A : Proposition L}
    {xs ys : List (Proposition L)} (h : xs = ys)
    {ht : (Expansion L A × ContextExpansion L xs) =
      (Expansion L A × ContextExpansion L ys)}
    (e : Expansion L A × ContextExpansion L ys) (v : AtomValuation L) :
    ((Eq.mpr ht e).1.holds v ∨ (Eq.mpr ht e).2.holds v) ↔
      (e.1.holds v ∨ e.2.holds v) := by
  cases h
  rfl

/-- Selecting one occurrence only reorders the context's disjunction. -/
theorem select_holds (A : Proposition L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (h : A ∈ xs) (v : AtomValuation L) :
    e.holds v ↔ ((select A e h).1.holds v ∨ (select A e h).2.holds v) := by
  induction e with
  | nil => exact False.elim (List.not_mem_nil h)
  | @cons B ys head tail ih =>
      by_cases hAB : A = B
      · subst B
        unfold select
        simp only [dite_eq_left (Eq.refl A), dite_true]
        rw [selected_mpr_holds (List.erase_cons_head A ys)]
        rfl
      · have ht : A ∈ ys := (List.mem_cons.mp h).resolve_left hAB
        have htail := ih ht
        have hstep :
            (head.holds v ∨ tail.holds v) ↔
              ((select A tail ht).1.holds v ∨
                (head.holds v ∨ (select A tail ht).2.holds v)) := by
          rw [htail]
          exact or_left_comm
        have herase : (B :: ys).erase A = B :: ys.erase A :=
          List.erase_cons_tail (by simpa only [beq_iff_eq] using Ne.symm hAB)
        unfold select
        simp only [dite_eq_right hAB]
        rw [selected_mpr_holds herase]
        exact hstep

/-- Erasing the selected head from a permutation leaves the tail permutation. -/
theorem erase_perm_tail {A : Proposition L} {xs ys : List (Proposition L)}
    (p : xs.Perm (A :: ys)) : (xs.erase A).Perm ys := by
  simpa only [List.erase_cons_head] using p.erase A

/-- Reorder supplied expansions to a prescribed permutation of their formula list. -/
def align (ys : List (Proposition L)) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (p : xs.Perm ys) : ContextExpansion L ys := by
  cases ys with
  | nil => exact .nil
  | cons A ys =>
      have hm : A ∈ xs := p.mem_iff.mpr List.mem_cons_self
      let picked := select A e hm
      exact .cons picked.1 (align ys picked.2 (erase_perm_tail p))
termination_by structural ys

/-- Alignment preserves the exact disjunction at every fixed atomic valuation. -/
theorem align_holds (ys : List (Proposition L)) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (p : xs.Perm ys) (v : AtomValuation L) :
    (align ys e p).holds v ↔ e.holds v := by
  induction ys generalizing xs with
  | nil =>
      have hx := p.eq_nil
      subst xs
      cases e
      rfl
  | cons A ys ih =>
      have hm : A ∈ xs := p.mem_iff.mpr List.mem_cons_self
      let picked := select A e hm
      have ht := ih picked.2 (erase_perm_tail p)
      change (picked.1.holds v ∨
        (align ys picked.2 (erase_perm_tail p)).holds v) ↔ e.holds v
      exact (or_congr Iff.rfl ht).trans (select_holds A e hm v).symm

/-- Permuting a supplied context preserves its validity. -/
theorem align_valid (ys : List (Proposition L)) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (p : xs.Perm ys) :
    (align ys e p).valid ↔ e.valid := by
  constructor
  · intro h v
    exact (align_holds ys e p v).mp (h v)
  · intro h v
    exact (align_holds ys e p v).mpr (h v)

end PRA243.Herbrand.ContextExpansion
