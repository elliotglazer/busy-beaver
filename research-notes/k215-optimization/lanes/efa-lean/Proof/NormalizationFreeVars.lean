module
public import Champion.EFA303.Proof.BoundNameNormalization

/-!
Syntactic free-variable preservation for the computed bound-name normalizer.
Source: review/efa1-alpha-substitution-source.txt, sections 1, 3 and 4.
Membership, rather than list order or multiplicity, represents the free-variable set.
-/

public section
namespace EFA1.Proof.NormalizationFreeVars
open EFA1.Syntax
open BoundNameNormalization

private theorem append_support {left right left' right' : List Nat} {y z : Nat}
    (hl : z ∈ left' → z = y ∨ z ∈ left)
    (hr : z ∈ right' → z = y ∨ z ∈ right)
    (h : z ∈ left' ++ right') : z = y ∨ z ∈ left ++ right := by
  rcases List.mem_append.mp h with h | h
  · rcases hl h with hy | ho
    · exact Or.inl hy
    · exact Or.inr (List.mem_append.mpr (Or.inl ho))
  · rcases hr h with hy | ho
    · exact Or.inl hy
    · exact Or.inr (List.mem_append.mpr (Or.inr ho))

/-- Renaming a term introduces no variable other than its replacement name. -/
theorem mem_termVars_subst_var (t : Term) (x y z : Nat)
    (h : z ∈ termVars (substTerm t x (.var y))) : z = y ∨ z ∈ termVars t := by
  induction t with
  | zero => exact False.elim (List.not_mem_nil h)
  | var i =>
      by_cases hi : i = x
      · have replaced : substTerm (.var i) x (.var y) = .var y :=
          ite_eq_left hi
        rw [replaced] at h
        exact Or.inl (List.mem_singleton.mp h)
      · have unchanged : substTerm (.var i) x (.var y) = .var i :=
          ite_eq_right hi
        rw [unchanged] at h
        exact Or.inr h
  | succ a ih => exact ih h
  | add a b iha ihb => exact append_support iha ihb h
  | mul a b iha ihb => exact append_support iha ihb h
  | pow a b iha ihb => exact append_support iha ihb h

/-- Successful formula renaming introduces no other free variable. -/
theorem mem_freeVars_subst_var (a b : Formula) (x y z : Nat)
    (success : subst? a x (.var y) = some b) (h : z ∈ freeVars b) :
    z = y ∨ z ∈ freeVars a := by
  induction a generalizing b with
  | falsum =>
      have hb : Formula.falsum = b := Option.some.inj success
      subst b
      exact False.elim (List.not_mem_nil h)
  | eq t u =>
      have hb : Formula.eq (substTerm t x (.var y)) (substTerm u x (.var y)) = b :=
        Option.some.inj success
      subst b
      exact append_support (mem_termVars_subst_var t x y z)
        (mem_termVars_subst_var u x y z) h
  | lt t u =>
      have hb : Formula.lt (substTerm t x (.var y)) (substTerm u x (.var y)) = b :=
        Option.some.inj success
      subst b
      exact append_support (mem_termVars_subst_var t x y z)
        (mem_termVars_subst_var u x y z) h
  | imp a c iha ihc =>
      cases ha : subst? a x (.var y) with
      | none =>
          simp only [subst?, ha] at success
          cases success
      | some a' =>
          cases hc : subst? c x (.var y) with
          | none =>
              simp only [subst?, ha, hc] at success
              cases success
          | some c' =>
              simp only [subst?, ha, hc] at success
              have hb : Formula.imp a' c' = b := Option.some.inj success
              subst b
              exact append_support (iha a' ha) (ihc c' hc) h
  | all i a ih =>
      simp only [subst?] at success
      split at success
      next _ =>
        have hb : Formula.all i a = b := Option.some.inj success
        subst b
        exact Or.inr h
      next _ =>
        split at success
        next _ => cases success
        next _ =>
          cases ha : subst? a x (.var y) with
          | none =>
              simp only [ha] at success
              cases success
          | some a' =>
              simp only [ha] at success
              have hb : Formula.all i a' = b := Option.some.inj success
              subst b
              have hh := List.mem_filter.mp h
              rcases ih a' ha hh.1 with hy | ho
              · exact Or.inl hy
              · exact Or.inr (List.mem_filter.mpr ⟨ho, hh.2⟩)

/-- Fresh alpha conversion preserves the exact free-variable membership relation. -/
theorem mem_freeVars_alpha_iff (a b : Formula) (x y : Nat) (hne : x ≠ y)
    (fresh : y ∉ formulaNames a) (success : subst? a x (.var y) = some b)
    (z : Nat) :
    z ∈ freeVars (.all x a) ↔ z ∈ freeVars (.all y b) := by
  have reverse := subst_var_inverse_of_fresh a b x y fresh success
  have no_x := not_free_of_subst_var a b x y hne success
  have no_y := not_free_of_not_mem_formulaNames a y fresh
  constructor
  · intro h
    have hh := List.mem_filter.mp h
    have hzx : z ≠ x := bne_iff_ne.mp hh.2
    have hzy : z ≠ y := fun he => no_y (he ▸ hh.1)
    have hb : z ∈ freeVars b :=
      (mem_freeVars_subst_var b a y x z reverse hh.1).resolve_left hzx
    exact List.mem_filter.mpr ⟨hb, bne_iff_ne.mpr hzy⟩
  · intro h
    have hh := List.mem_filter.mp h
    have hzy : z ≠ y := bne_iff_ne.mp hh.2
    have hzx : z ≠ x := fun he => no_x (he ▸ hh.1)
    have ha : z ∈ freeVars a :=
      (mem_freeVars_subst_var a b x y z success hh.1).resolve_left hzy
    exact List.mem_filter.mpr ⟨ha, bne_iff_ne.mpr hzx⟩

/-- The actual uniform normalizer preserves every free variable in both directions. -/
theorem mem_freeVars_normalize_iff (a : Formula) (forbidden : List Nat) (z : Nat) :
    z ∈ freeVars (normalize a forbidden).result ↔ z ∈ freeVars a := by
  induction a generalizing forbidden with
  | falsum => rfl
  | eq t u => rfl
  | lt t u => rfl
  | imp a b iha ihb =>
      let left := normalize a forbidden
      let right := normalize b (boundNames left.result ++ forbidden)
      change z ∈ freeVars (.imp left.result right.result) ↔ z ∈ freeVars (.imp a b)
      simp only [freeVars, List.mem_append]
      exact or_congr (iha forbidden) (ihb (boundNames left.result ++ forbidden))
  | all i a ih =>
      let body := normalize a forbidden
      let avoid := formulaNames body.result ++ (forbidden ++ [i])
      let j := freshName avoid
      have hj : j ∉ avoid := freshName_not_mem avoid
      have namesFresh : j ∉ formulaNames body.result := not_mem_left hj
      have oldFresh : j ∉ [i] := not_mem_right (not_mem_right hj)
      have distinctOld : i ≠ j := fun h => oldFresh (List.mem_singleton.mpr h.symm)
      let renamed := renameFresh body.result i j namesFresh
      change z ∈ freeVars (.all j renamed.val) ↔ z ∈ freeVars (.all i a)
      have alpha := mem_freeVars_alpha_iff body.result renamed.val i j distinctOld
        namesFresh renamed.property z
      have underBinder : z ∈ freeVars (.all i body.result) ↔ z ∈ freeVars (.all i a) := by
        simp only [freeVars, List.mem_filter]
        exact and_congr (ih forbidden) Iff.rfl
      exact alpha.symm.trans underBinder

end EFA1.Proof.NormalizationFreeVars
