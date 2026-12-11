module

public import modalSets

/-!
# Two-sorted syntax and its interpretation in the alternating-column calculus

The variable number determines its sort by parity. Probe labels 0 and 1 are
reserved, and all ordinary variable labels are codes of refutable formulas.
The syntax is FOFormula with a formation predicate for the two atomic cases.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Two

open FOFormula

def tag (x : Nat) : Nat := x % 2
def lab (x : Nat) : Nat := cObj (x+2)

theorem tag_ne_lab (x y : Nat) : tag x ≠ lab y := by
  have h : y+2 < lab y := cObj_gt _
  unfold tag; omega

theorem lab_ne_tag (x y : Nat) : lab x ≠ tag y := (tag_ne_lab _ _).symm

theorem lab_ne {x y : Nat} (h : x ≠ y) : lab x ≠ lab y := by
  intro e; have he : x+2 = y+2 := cObj_inj e; omega

theorem tag_diff {x y : Nat} (h : tag x ≠ tag y) : x ≠ y := fun e => h (congrArg tag e)

theorem refutable (x : Nat) : OldCGB2Proof (cI (lab x) cF) := gb2_cObj _

/-- A fresh name of a prescribed sort above a bound. -/
def fresh (x B : Nat) := 2 * (B+1) + tag x

theorem fresh_gt (x B : Nat) : B < fresh x B := by unfold fresh; omega
theorem tag_fresh (x B : Nat) : tag (fresh x B) = tag x := by unfold fresh tag; omega

def Form : FOFormula → Prop
  | .bot => True
  | .eq a b => tag a = tag b
  | .mem a b => tag a ≠ tag b
  | .imp φ ψ => Form φ ∧ Form ψ
  | .all _ φ => Form φ

def tr : FOFormula → Nat
  | .bot => cF
  | .eq a b => cColEq (tag a) (lab a) (lab b)
  | .mem a b => cColMem (tag a) (tag b) (lab a) (lab b)
  | .imp φ ψ => cI (tr φ) (tr ψ)
  | .all x φ => cQ (lab x) (tr φ)

theorem pure_tr (φ : FOFormula) : cPureMem (tr φ) = true := by
  induction φ with
  | bot => exact cPureMem_cF
  | eq => exact cPureMem_cColEq _ _ _
  | mem => exact cPureMem_cColMem _ _ _ _
  | imp φ ψ ih ik => rw [tr, cPureMem_cI, ih, ik]; rfl
  | all x φ ih => rw [tr, cPureMem_cQ, ih]

theorem probe_free (u : Nat) (φ : FOFormula) : cFree (tag u) (tr φ) = false := by
  induction φ with
  | bot => exact cFree_cF _
  | eq => exact cFree_cColEq (tag_ne_lab _ _) (tag_ne_lab _ _)
  | mem => exact cFree_cColMem (tag_ne_lab _ _) (tag_ne_lab _ _)
  | imp φ ψ ih ik => rw [tr, cFree_cI, ih, ik]; rfl
  | all x φ ih => rw [tr, cFree_cQ, ite_eq_right (tag_ne_lab u x), ih]

theorem tr_free {u : Nat} {φ : FOFormula} (h : φ.hasFree u = false) :
    cFree (lab u) (tr φ) = false := by
  induction φ with
  | bot => exact cFree_cF _
  | eq a b =>
    rw [hasFree, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    exact cFree_cColEq (lab_ne h.1) (lab_ne h.2)
  | mem a b =>
    rw [hasFree, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    exact cFree_cColMem (lab_ne h.1) (lab_ne h.2)
  | imp φ ψ ih ik =>
    rw [hasFree, Bool.or_eq_false_iff] at h
    rw [tr, cFree_cI, ih h.1, ik h.2]; rfl
  | all x φ ih =>
    rw [tr, cFree_cQ]
    by_cases e : u = x
    · rw [ite_eq_left (congrArg lab e)]
    rw [hasFree, natEq_false_of_ne e, Bool.not_false, Bool.true_and] at h
    rw [ite_eq_right (lab_ne e), ih h]

theorem stable {u : Nat} {φ : FOFormula} (h : φ.hasFree u = false) :
    OldCGB2Proof (cI (tr φ) (cQ (lab u) (tr φ))) :=
  gb2_cVacQuant _ _ (pure_tr _) (tr_free h)

theorem tag_subst (a : Nat) {x y : Nat} (h : tag x = tag y) :
    tag (if a = x then y else a) = tag a := by
  by_cases e : a = x
  · rw [ite_eq_left e, e, h]
  rw [ite_eq_right e]

theorem Form.subst {φ : FOFormula} {x y : Nat} (hφ : Form φ) (h : tag x = tag y) :
    Form (φ.subst x y) := by
  induction φ with
  | bot => trivial
  | eq a b => rw [FOFormula.subst, Form, tag_subst a h, tag_subst b h]; exact hφ
  | mem a b => rw [FOFormula.subst, Form, tag_subst a h, tag_subst b h]; exact hφ
  | imp φ ψ ih ik => exact ⟨ih hφ.1, ik hφ.2⟩
  | all z φ ih =>
    rw [FOFormula.subst]
    by_cases e : z = x
    · rw [ite_eq_left e]; exact hφ
    rw [ite_eq_right e]; exact ih hφ

private theorem step (a x y : Nat) : cGB2ProvL [tr (.eq x y)]
    (cColEq (tag a) (lab a) (lab (if a = x then y else a))) := by
  by_cases e : a = x
  · rw [ite_eq_left e, e]; exact cGB2ProvL_head _ _
  rw [ite_eq_right e]; exact cGB2ProvL_of_proof (gb2_cColRefl _ _)

theorem iff_trans {Γ : List Nat} {a b c : Nat} (h : cGB2ProvL Γ (cIff a b))
    (k : cGB2ProvL Γ (cIff b c)) : cGB2ProvL Γ (cIff a c) :=
  gb2_cAnd_intro (cGB2ProvL_comp (gb2_cAnd_left h) (gb2_cAnd_left k))
    (cGB2ProvL_comp (gb2_cAnd_right k) (gb2_cAnd_right h))

theorem eq_right {Γ : List Nat} {i a b : Nat} (c : Nat) (h : cGB2ProvL Γ (cColEq i a b)) :
    cGB2ProvL Γ (cIff (cColEq i c a) (cColEq i c b)) :=
  gb2_cAnd_intro
    (cGB2ProvL_imp_intro (cGB2ProvL_colTrans (cGB2ProvL_head _ _) (cGB2ProvL_tail h)))
    (cGB2ProvL_imp_intro (cGB2ProvL_colTrans (cGB2ProvL_head _ _) (cGB2ProvL_tail (cGB2ProvL_colSym h))))

theorem mem_right {Γ : List Nat} {j a b : Nat} (i c : Nat) (h : cGB2ProvL Γ (cColEq j a b)) :
    cGB2ProvL Γ (cIff (cColMem i j c a) (cColMem i j c b)) :=
  gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColMemRight _ _ _ _ _)) h)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColMemRight _ _ _ _ _)) (cGB2ProvL_colSym h))

theorem dist (v a b : Nat) :
    OldCGB2Proof (cI (cQ v (cI a b)) (cI (cQ v a) (cQ v b))) :=
  OldCGB2Proof.mp (gb2_cSwap _ _ _) (gb2_cAxA1 a v b)

theorem q_iff {Γ : List Nat} {a b : Nat} (v : Nat)
    (hv : ∀ c ∈ Γ, OldCGB2Proof (cI c (cQ v c))) (h : cGB2ProvL Γ (cIff a b)) :
    cGB2ProvL Γ (cIff (cQ v a) (cQ v b)) :=
  gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (dist v _ _))
      (cGB2ProvL_gen_vac v hv (gb2_cAnd_left h)))
    (cGB2ProvL_mp (cGB2ProvL_of_proof (dist v _ _))
      (cGB2ProvL_gen_vac v hv (gb2_cAnd_right h)))

/-- Structural equality transfer for an arbitrary two-sorted formula. A binder x shadows
    the substitution, so only a potentially capturing binder y needs to be excluded. -/
theorem congr_ctx {φ : FOFormula} {x y : Nat} (hφ : Form φ)
    (h : tag x = tag y) (hb : φ.hasBound y = false) :
    cGB2ProvL [tr (.eq x y)] (cIff (tr φ) (tr (φ.subst x y))) := by
  induction φ with
  | bot => exact cGB2ProvL_of_proof (gb2_cIffRefl _)
  | eq a b =>
    simp only [FOFormula.subst, tr, tag_subst a h]
    have hr := step b x y
    rw [← show tag a = tag b from hφ] at hr
    exact iff_trans (cGB2ProvL_iffColEq _ (step a x y)) (eq_right _ hr)
  | mem a b =>
    simp only [FOFormula.subst, tr, tag_subst a h, tag_subst b h]
    exact iff_trans (cGB2ProvL_iffColMem _ (tag_ne_lab _ _) (tag_ne_lab _ _) (step a x y))
      (mem_right _ _ (step b x y))
  | imp φ ψ ih ik =>
    rw [hasBound, Bool.or_eq_false_iff] at hb
    exact cGB2ProvL_iffImp (ih hφ.1 hb.1) (ik hφ.2 hb.2)
  | all z φ ih =>
    rw [FOFormula.subst]
    by_cases e : z = x
    · rw [ite_eq_left e]; exact cGB2ProvL_of_proof (gb2_cIffRefl _)
    rw [ite_eq_right e]
    rw [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hb
    refine q_iff (lab z) ?_ (ih hφ hb.2)
    intro a ha; rw [List.mem_singleton] at ha; subst a
    exact gb2_cVacQuant _ _ (pure_tr _) (cFree_cColEq (lab_ne e) (lab_ne hb.1.symm))

theorem congr {φ : FOFormula} {x y : Nat} (hφ : Form φ)
    (h : tag x = tag y) (hb : φ.hasBound y = false) :
    OldCGB2Proof (cI (tr (.eq x y)) (cIff (tr φ) (tr (φ.subst x y)))) :=
  @cGB2ProvL_imp_intro [] _ _ (congr_ctx hφ h hb)

theorem specialize {φ : FOFormula} {x y : Nat} (hφ : Form φ)
    (h : tag x = tag y) (hb : φ.hasBound y = false) :
    OldCGB2Proof (cI (tr (.all x φ)) (tr (φ.subst x y))) := by
  by_cases e : x = y
  · subst y; rw [subst_self]; exact gb2_cT _ _ (pure_tr _)
  exact gb2_cColSpec (tag x) (lab x) (lab y) _ _ (tag_ne_lab _ _) (refutable _)
    (pure_tr _) (pure_tr _) (tr_free (hasFree_subst_self_false e φ))
    (gb2_cComp (congr hφ h hb) (gb2_cAnd_elimL _ _))

/-- Rename one binder to an unused same-sort variable. The old name may be
    shadowed inside the matrix. Both directions use the very same congruence proof. -/
theorem alpha {φ : FOFormula} {x y : Nat} (hφ : Form φ)
    (h : tag x = tag y) (hxy : x ≠ y) (hy : φ.usesVar y = false) :
    OldCGB2Proof (cIff (tr (.all x φ)) (tr (.all y (φ.subst x y)))) := by
  have hf := hasFree_eq_false_of_usesVar hy
  have hb := hasBound_eq_false_of_usesVar hy
  have h₁ : OldCGB2Proof (cI (tr (.all x φ)) (cQ (lab y) (tr (.all x φ)))) :=
    stable (by rw [hasFree, hf, Bool.and_false])
  have h₂ : OldCGB2Proof (cI (tr (.all y (φ.subst x y))) (cQ (lab x) (tr (.all y (φ.subst x y))))) :=
    stable (by rw [hasFree, hasFree_subst_self_false hxy, Bool.and_false])
  have hc := gb2_cComp (congr hφ h hb) (gb2_cAnd_elimR _ _)
  have hs := gb2_cComp (gb2_cColSym (tag x) (lab y) (lab x)) hc
  have hbwd := gb2_cColSpec (tag x) (lab y) (lab x) _ _ (tag_ne_lab _ _) (refutable _)
    (pure_tr _) (pure_tr _) (tr_free hf) hs
  exact @gb2_cAnd_intro [] _ _
    (gb2_cComp h₁ (gb2_cRM _ _ _ (specialize hφ h hb))) (gb2_cComp h₂ (gb2_cRM _ _ _ hbwd))

/-- Rename the binders from the inside out. Each new name exceeds B, the old binder,
    and every name in the already freshened matrix. Branches may reuse disjoint scopes. -/
def clean (B : Nat) : FOFormula → FOFormula
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem a b => .mem a b
  | .imp φ ψ => .imp (clean B φ) (clean B ψ)
  | .all x φ =>
    let ψ := clean B φ
    let y := fresh x (B + x + ψ.freshVar)
    .all y (ψ.subst x y)

theorem clean_form (B : Nat) {φ : FOFormula} (hφ : Form φ) : Form (clean B φ) := by
  induction φ with
  | bot | eq | mem => exact hφ
  | imp φ ψ ih ik => exact ⟨ih hφ.1, ik hφ.2⟩
  | all x φ ih => exact (ih hφ).subst (tag_fresh _ _).symm

theorem clean_bound (B u : Nat) (φ : FOFormula) (hu : u ≤ B) :
    (clean B φ).hasBound u = false := by
  induction φ with
  | bot | eq | mem => rfl
  | imp φ ψ ih ik => rw [clean, hasBound, ih, ik]; rfl
  | all x φ ih =>
    have hy := fresh_gt x (B+x+(clean B φ).freshVar)
    simp only [clean, hasBound, hasBound_subst, ih, Bool.or_false, natEq_eq_false]
    omega

theorem clean_free (B u : Nat) (φ : FOFormula) : (clean B φ).hasFree u = φ.hasFree u := by
  induction φ with
  | bot | eq | mem => rfl
  | imp φ ψ ih ik => rw [clean, hasFree, hasFree, ih, ik]
  | all x φ ih =>
    let y := fresh x (B+x+(clean B φ).freshVar)
    have hy : B+x+(clean B φ).freshVar < y := fresh_gt _ _
    have hxy : x ≠ y := by omega
    change (FOFormula.all y ((clean B φ).subst x y)).hasFree u = _
    rw [hasFree, hasFree]
    by_cases eu : u = x
    · subst u; rw [hasFree_subst_self_false hxy, natEq_self, Bool.and_false]; rfl
    by_cases ey : u = y
    · subst u
      have hf : (clean B φ).hasFree y = false :=
        hasFree_eq_false_of_usesVar (usesVar_of_ge_freshVar _ (by omega))
      rw [natEq_self, ← ih, hf, Bool.and_false]; rfl
    rw [hasFree_subst_ne eu ey, ih, natEq_false_of_ne eu, natEq_false_of_ne ey]

theorem clean_iff (B : Nat) {φ : FOFormula} (hφ : Form φ) :
    OldCGB2Proof (cIff (tr φ) (tr (clean B φ))) := by
  induction φ with
  | bot | eq | mem => exact gb2_cIffRefl _
  | imp φ ψ ih ik => exact @cGB2ProvL_iffImp [] _ _ _ _ (ih hφ.1) (ik hφ.2)
  | all x φ ih =>
    let y := fresh x (B+x+(clean B φ).freshVar)
    have hy : B+x+(clean B φ).freshVar < y := fresh_gt _ _
    have hu : (clean B φ).usesVar y = false := usesVar_of_ge_freshVar _ (by omega)
    have hn := alpha (x := x) (clean_form B (φ := φ) hφ) (tag_fresh _ _).symm (by omega) hu
    exact @iff_trans [] _ _ _ (@q_iff [] _ _ (lab x) (by simp) (ih hφ)) hn

/-- Automatic capture avoidance for unrestricted same-sort specialization. -/
def instanceAt (x y : Nat) (φ : FOFormula) := (clean y φ).subst x y

theorem specialize_clean {φ : FOFormula} {x y : Nat} (hφ : Form φ) (h : tag x = tag y) :
    OldCGB2Proof (cI (tr (.all x φ)) (tr (instanceAt x y φ))) :=
  gb2_cComp (gb2_cRM _ _ _ (@gb2_cAnd_left [] _ _ (clean_iff y hφ)))
    (specialize (clean_form y hφ) h (clean_bound y y φ (Nat.le_refl _)))

#print axioms congr
#print axioms specialize
#print axioms alpha
#print axioms clean_bound
#print axioms clean_free
#print axioms clean_iff
#print axioms specialize_clean
end ConjectureMachines.Zf173.Logic.Two
