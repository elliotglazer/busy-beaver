module
public import Champion.EFA303.Proof.NamedSubstitution

/-!
The term cases of fresh-variable inversion and removal of the replaced name.
Source: review/efa1-alpha-substitution-source.txt, section 1, FWD/BACK/FRESH.
Only the exact frozen EFA1 term constructors and substitution are used.
-/

public section
namespace EFA1.Syntax

private theorem substTerm_var_same (x : Nat) (u : Term) :
    substTerm (.var x) x u = u := by
  change (if x = x then u else Term.var x) = u
  exact ite_eq_left rfl

private theorem substTerm_var_other (i x : Nat) (u : Term) (h : i ≠ x) :
    substTerm (.var i) x u = .var i := by
  change (if i = x then u else Term.var i) = Term.var i
  exact ite_eq_right h

private theorem fresh_left {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ xs :=
  fun hx => h (List.mem_append.mpr (Or.inl hx))

private theorem fresh_right {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ ys :=
  fun hx => h (List.mem_append.mpr (Or.inr hx))

/-- Renaming to a name absent from the original term has the literal inverse. -/
theorem substTerm_var_inverse (t : Term) (x y : Nat)
    (fresh : y ∉ termVars t) :
    substTerm (substTerm t x (.var y)) y (.var x) = t := by
  induction t with
  | zero => rfl
  | var i =>
      have hiy : i ≠ y := by
        intro h
        subst i
        exact fresh (List.mem_singleton_self y)
      by_cases hi : i = x
      · subst i
        rw [substTerm_var_same, substTerm_var_same]
      · rw [substTerm_var_other i x (.var y) hi]
        exact substTerm_var_other i y (.var x) hiy
  | succ a ih => exact congrArg Term.succ (ih fresh)
  | add a b iha ihb =>
      simp only [substTerm, iha (fresh_left fresh), ihb (fresh_right fresh)]
  | mul a b iha ihb =>
      simp only [substTerm, iha (fresh_left fresh), ihb (fresh_right fresh)]
  | pow a b iha ihb =>
      simp only [substTerm, iha (fresh_left fresh), ihb (fresh_right fresh)]

/-- Renaming to a distinct name removes every occurrence of the replaced name. -/
theorem not_mem_substTerm_var (t : Term) (x y : Nat) (hne : x ≠ y) :
    x ∉ termVars (substTerm t x (.var y)) := by
  induction t with
  | zero => exact List.not_mem_nil
  | var i =>
      by_cases hi : i = x
      · subst i
        rw [substTerm_var_same]
        simpa only [termVars, List.mem_singleton] using hne
      · rw [substTerm_var_other i x (.var y) hi]
        simpa only [termVars, List.mem_singleton] using Ne.symm hi
  | succ a ih => exact ih
  | add a b iha ihb => exact List.not_mem_append iha ihb
  | mul a b iha ihb => exact List.not_mem_append iha ihb
  | pow a b iha ihb => exact List.not_mem_append iha ihb

end EFA1.Syntax
