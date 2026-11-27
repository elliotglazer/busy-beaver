module
public import Champion.EFA303.Proof.NamedContextCongruence
import Init.Data.List.Pairwise

/-!
Uniform fresh and distinct bound-name normalization with finite proof outputs.
Source: review/efa1-alpha-substitution-source.txt, sections 3 and 4.
The recursion is on the original formula. Renamed syntax is never a recursion input.
-/

@[expose] public section
namespace EFA1.Proof.BoundNameNormalization
open EFA1.Syntax
open NamedContextCongruence

/-- Every binding label, in syntactic order and with multiplicity retained. -/
def boundNames : Formula → List Nat
  | .falsum | .eq _ _ | .lt _ _ => []
  | .imp a b => boundNames a ++ boundNames b
  | .all i a => i :: boundNames a

/-- Every binding label is present in the complete list of formula names. -/
theorem mem_formulaNames_of_mem_boundNames (a : Formula) (x : Nat)
    (h : x ∈ boundNames a) : x ∈ formulaNames a := by
  induction a with
  | falsum => exact False.elim (List.not_mem_nil h)
  | eq t u => exact False.elim (List.not_mem_nil h)
  | lt t u => exact False.elim (List.not_mem_nil h)
  | imp a b iha ihb =>
      rcases List.mem_append.mp h with ha | hb
      · exact List.mem_append.mpr (Or.inl (iha ha))
      · exact List.mem_append.mpr (Or.inr (ihb hb))
  | all i a ih =>
      rcases List.mem_cons.mp h with hi | ha
      · exact List.mem_cons.mpr (Or.inl hi)
      · exact List.mem_cons.mpr (Or.inr (ih ha))

/-- Successful partial substitution preserves the exact list of binding labels. -/
theorem boundNames_subst (a b : Formula) (x : Nat) (u : Term)
    (success : subst? a x u = some b) : boundNames b = boundNames a := by
  induction a generalizing b with
  | falsum =>
      have hb : Formula.falsum = b := Option.some.inj success
      subst b
      rfl
  | eq t v =>
      have hb : Formula.eq (substTerm t x u) (substTerm v x u) = b :=
        Option.some.inj success
      subst b
      rfl
  | lt t v =>
      have hb : Formula.lt (substTerm t x u) (substTerm v x u) = b :=
        Option.some.inj success
      subst b
      rfl
  | imp a c iha ihc =>
      cases ha : subst? a x u with
      | none =>
          simp only [subst?, ha] at success
          cases success
      | some a' =>
          cases hc : subst? c x u with
          | none =>
              simp only [subst?, ha, hc] at success
              cases success
          | some c' =>
              simp only [subst?, ha, hc] at success
              have hb : Formula.imp a' c' = b := Option.some.inj success
              subst b
              change boundNames a' ++ boundNames c' = boundNames a ++ boundNames c
              rw [iha a' ha, ihc c' hc]
  | all i a ih =>
      simp only [subst?] at success
      split at success
      next _ =>
        have hb : Formula.all i a = b := Option.some.inj success
        subst b
        rfl
      next _ =>
        split at success
        next _ => cases success
        next _ =>
          cases ha : subst? a x u with
          | none =>
              simp only [ha] at success
              cases success
          | some a' =>
              simp only [ha] at success
              have hb : Formula.all i a' = b := Option.some.inj success
              subst b
              exact congrArg (List.cons i) (ih a' ha)

def nameBound : List Nat → Nat
  | [] => 0
  | i :: is => max i (nameBound is)

theorem le_nameBound (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    i ≤ nameBound xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons j js ih =>
      rcases List.mem_cons.mp h with hi | hi
      · subst i
        exact Nat.le_max_left j (nameBound js)
      · exact Nat.le_trans (ih hi) (Nat.le_max_right j (nameBound js))

def freshName (xs : List Nat) : Nat := (nameBound xs).succ

theorem freshName_not_mem (xs : List Nat) : freshName xs ∉ xs := by
  intro h
  exact Nat.not_succ_le_self (nameBound xs) (le_nameBound xs (freshName xs) h)

theorem not_mem_left {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ xs :=
  fun hx => h (List.mem_append.mpr (Or.inl hx))

theorem not_mem_right {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ ys :=
  fun hx => h (List.mem_append.mpr (Or.inr hx))

/-- Extract the actual successful result by inspecting the partial substitution. -/
def renameFresh (a : Formula) (x y : Nat) (fresh : y ∉ formulaNames a) :
    {b : Formula // subst? a x (.var y) = some b} :=
  match success : subst? a x (.var y) with
  | some b => ⟨b, rfl⟩
  | none => False.elim (by
      obtain ⟨b, hb⟩ := exists_subst_var_of_fresh a x y fresh
      rw [success] at hb
      cases hb)

/-- A computed normal form, its fresh distinct binders and both finite proofs. -/
structure Normalized (original : Formula) (forbidden : List Nat) where
  result : Formula
  fresh : ∀ x : Nat, x ∈ boundNames result → x ∉ forbidden
  distinct : (boundNames result).Nodup
  forward : Derivation (.imp original result)
  backward : Derivation (.imp result original)

def atomic (a : Formula) (forbidden : List Nat)
    (empty : boundNames a = []) : Normalized a forbidden where
  result := a
  fresh := by
    intro x hx
    rw [empty] at hx
    exact False.elim (List.not_mem_nil hx)
  distinct := by
    rw [empty]
    exact List.nodup_nil
  forward := identity a
  backward := identity a

/-- Combine two already computed implication-child normalizations. -/
def normalizedImp {a b : Formula} {forbidden : List Nat}
    (left : Normalized a forbidden)
    (right : Normalized b (boundNames left.result ++ forbidden)) :
    Normalized (.imp a b) forbidden :=
  { result := .imp left.result right.result
    fresh := by
      intro x hx
      rcases List.mem_append.mp hx with hl | hr
      · exact left.fresh x hl
      · exact fun hf => right.fresh x hr (List.mem_append.mpr (Or.inr hf))
    distinct := List.nodup_append.mpr
      ⟨left.distinct, right.distinct, fun x hx y hy hxy =>
        right.fresh y hy (List.mem_append.mpr (Or.inl (hxy ▸ hx)))⟩
    forward := impCongr a left.result b right.result left.backward right.forward
    backward := impCongr left.result a right.result b left.forward right.backward }

/-- Complete one universal node from its already computed body normalization. -/
def normalizedAll (i : Nat) (a : Formula) (forbidden : List Nat)
    (body : Normalized a forbidden) : Normalized (.all i a) forbidden :=
  let avoid := formulaNames body.result ++ (forbidden ++ [i])
  let j := freshName avoid
  let hj : j ∉ avoid := freshName_not_mem avoid
  let namesFresh : j ∉ formulaNames body.result := not_mem_left hj
  let forbiddenFresh : j ∉ forbidden := not_mem_left (not_mem_right hj)
  let oldFresh : j ∉ [i] := not_mem_right (not_mem_right hj)
  let distinctOld : i ≠ j := fun h => oldFresh (List.mem_singleton.mpr h.symm)
  let renamed := renameFresh body.result i j namesFresh
  let sameBounds : boundNames renamed.val = boundNames body.result :=
    boundNames_subst body.result renamed.val i (.var j) renamed.property
  let newBoundFresh : j ∉ boundNames renamed.val := by
    rw [sameBounds]
    exact fun h => namesFresh (mem_formulaNames_of_mem_boundNames body.result j h)
  { result := .all j renamed.val
    fresh := by
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        exact forbiddenFresh
      · exact body.fresh x (sameBounds ▸ hx)
    distinct := List.nodup_cons.mpr
      ⟨newBoundFresh, sameBounds.symm ▸ body.distinct⟩
    forward := compose (allCongr i a body.result body.forward)
      (NamedAlpha.alphaForward body.result renamed.val i j namesFresh renamed.property)
    backward := compose
      (NamedAlpha.alphaBackward body.result renamed.val i j distinctOld
        namesFresh renamed.property)
      (allCongr i body.result a body.backward) }

/-- Normalize every binder, preserving actual finite proofs in both directions. -/
def normalize : (a : Formula) → (forbidden : List Nat) → Normalized a forbidden
  | .falsum, forbidden => atomic .falsum forbidden rfl
  | .eq t u, forbidden => atomic (.eq t u) forbidden rfl
  | .lt t u, forbidden => atomic (.lt t u) forbidden rfl
  | .imp a b, forbidden =>
      let left := normalize a forbidden
      normalizedImp left (normalize b (boundNames left.result ++ forbidden))
  | .all i a, forbidden => normalizedAll i a forbidden (normalize a forbidden)

end EFA1.Proof.BoundNameNormalization
