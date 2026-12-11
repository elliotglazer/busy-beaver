module

public import Modal

/-!
# Alternating columns and two-sorted selection

Theorems about the native calculus of ColBase. Only same-label existential rules and
the previously derived column-copying theorem are used for changing labels.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic

theorem cGB2ProvL_comp {L : List Nat} {a b c : Nat} (h : cGB2ProvL L (cI a b))
    (k : cGB2ProvL L (cI b c)) : cGB2ProvL L (cI a c) :=
  cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cB _ _ _)) h) k

theorem gb2_cAnd_vac {v a b : Nat} (ha : OldCGB2Proof (cI a (cQ v a)))
    (hb : OldCGB2Proof (cI b (cQ v b))) : OldCGB2Proof (cI (cAnd a b) (cQ v (cAnd a b))) :=
  gb2_cImp_vacQuant v _ _ (gb2_cImp_vacQuant v _ _ ha
    (gb2_cImp_vacQuant v _ _ hb (gb2_cExFalso _))) (gb2_cExFalso _)

theorem gb2_cEx_vac (x c : Nat) (hp : cPureMem c = true) : OldCGB2Proof (cI (cEx x c) (cQ x (cEx x c))) :=
  gb2_cImp_vacQuant x _ _ (gb2_cFour x _ (by rw [cPureMem_cI, hp, cPureMem_cF]; rfl)) (gb2_cExFalso _)

theorem gb2_cEx_neg_vac (x c : Nat) (hp : cPureMem c = true) :
    OldCGB2Proof (cI (cI (cEx x c) cF) (cQ x (cI (cEx x c) cF))) :=
  gb2_cImp_vacQuant x _ _ (gb2_cEx_vac x c hp) (gb2_cExFalso _)

/-- Normal modal logic transports an existential under a stable antecedent.
    Both matrices may be arbitrary raw codes. -/
theorem gb2_cExTransport {x A C B : Nat} (hA : OldCGB2Proof (cI A (cQ x A)))
    (h : OldCGB2Proof (cI A (cI C B))) : OldCGB2Proof (cI A (cI (cEx x C) (cEx x B))) := by
  let u := cI B cF
  let v := cI C cF
  have k : OldCGB2Proof (cI A (cQ x (cI u v))) :=
    gb2_cComp hA (gb2_cRM x _ _ (gb2_cComp h (gb2_cContra C B)))
  have f := OldCGB2Proof.mp (gb2_cSwap (cQ x u) (cQ x (cI u v)) (cQ x v)) (gb2_cAxA1 u x v)
  exact gb2_cComp k (gb2_cComp f (gb2_cContra _ _))

/-- Eliminate an existential in one stable antecedent. The witness matrix is unrestricted. -/
theorem gb2_cExDed {x A C B : Nat} (hA : OldCGB2Proof (cI A (cQ x A)))
    (hB : OldCGB2Proof (cI (cI B cF) (cQ x (cI B cF))))
    (h : OldCGB2Proof (cI A (cI C B))) : OldCGB2Proof (cI A (cI (cEx x C) B)) :=
  gb2_cComp (gb2_cExTransport hA h)
    (OldCGB2Proof.mp (gb2_cB' _ _ _) (gb2_cComp (gb2_cNegCongr hB) (gb2_cDne B)))

theorem gb2_cColSym (i x y : Nat) : OldCGB2Proof (cI (cColEq i x y) (cColEq i y x)) := by
  refine gb2_cRM i _ _ ?_
  have h := cGB2ProvL_head (cIff (cMt i x) (cMt i y)) []
  exact @cGB2ProvL_imp_intro [] _ _ (gb2_cAnd_intro (gb2_cAnd_right h) (gb2_cAnd_left h))

theorem gb2_cColTrans (i x y z : Nat) :
    OldCGB2Proof (cI (cColEq i x y) (cI (cColEq i y z) (cColEq i x z))) := by
  let X := cMt i x
  let Y := cMt i y
  let Z := cMt i z
  have hp : OldCGB2Proof (cI (cIff X Y) (cI (cIff Y Z) (cIff X Z))) := by
    have h1 := cGB2ProvL_tail (a := cIff Y Z) (cGB2ProvL_head (cIff X Y) [])
    have h2 := cGB2ProvL_head (cIff Y Z) [cIff X Y]
    exact @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (gb2_cAnd_intro
      (cGB2ProvL_comp (gb2_cAnd_left h1) (gb2_cAnd_left h2))
      (cGB2ProvL_comp (gb2_cAnd_right h2) (gb2_cAnd_right h1))))
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_qmp (cGB2ProvL_qmp (cGB2ProvL_of_proof (OldCGB2Proof.gen i hp))
    (cGB2ProvL_tail (cGB2ProvL_head _ _))) (cGB2ProvL_head _ _)

theorem cGB2ProvL_colSym {L : List Nat} {i x y : Nat} (h : cGB2ProvL L (cColEq i x y)) :
    cGB2ProvL L (cColEq i y x) := cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColSym _ _ _)) h

theorem cGB2ProvL_colTrans {L : List Nat} {i x y z : Nat} (h : cGB2ProvL L (cColEq i x y))
    (k : cGB2ProvL L (cColEq i y z)) : cGB2ProvL L (cColEq i x z) :=
  cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColTrans _ _ _ _)) h) k

def cColMem (i j x y : Nat) := cEx j (cAnd (cColEq i x j) (cMt j y))

theorem cPureMem_cColMem (i j x y : Nat) : cPureMem (cColMem i j x y) = true := by
  rw [cColMem, cPureMem_cEx, cPureMem_cAnd, cPureMem_cColEq, cPureMem_cMt]; rfl

theorem cFree_cColMem {v i j x y : Nat} (hvx : v ≠ x) (hvy : v ≠ y) :
    cFree v (cColMem i j x y) = false := by
  rw [cColMem, cFree_cEx]
  by_cases h : v = j
  · rw [ite_eq_left h]
  rw [ite_eq_right h, cFree_cAnd, cFree_cColEq hvx h, cFree_cMt, natEq_false_of_ne hvy,
    natEq_false_of_ne h]; rfl

theorem gb2_cColMemLeft (i j x y z : Nat) (hjx : j ≠ x) (hjy : j ≠ y) :
    OldCGB2Proof (cI (cColEq i x y) (cI (cColMem i j x z) (cColMem i j y z))) := by
  refine gb2_cExTransport (gb2_cVacQuant j _ (cPureMem_cColEq _ _ _) (cFree_cColEq hjx hjy)) ?_
  have h := cGB2ProvL_head (cAnd (cColEq i x j) (cMt j z)) [cColEq i x y]
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  exact gb2_cAnd_intro (cGB2ProvL_colTrans (cGB2ProvL_colSym
    (cGB2ProvL_tail (cGB2ProvL_head _ _))) (gb2_cAnd_left h)) (gb2_cAnd_right h)

theorem gb2_cColMemRight (i j x y z : Nat) :
    OldCGB2Proof (cI (cColEq j y z) (cI (cColMem i j x y) (cColMem i j x z))) := by
  have hp : cPureMem (cIff (cMt j y) (cMt j z)) = true := by
    simp only [cIff,cPureMem_cAnd,cPureMem_cI,cPureMem_cMt,Bool.and_self]
  refine gb2_cExTransport (gb2_cFour j _ hp) ?_
  have h := cGB2ProvL_head (cAnd (cColEq i x j) (cMt j y)) [cColEq j y z]
  have ht := gb2_cComp (gb2_cT j (cIff (cMt j y) (cMt j z)) hp) (gb2_cAnd_elimL _ _)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  exact gb2_cAnd_intro (gb2_cAnd_left h)
    (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ht)
      (cGB2ProvL_tail (cGB2ProvL_head _ _))) (gb2_cAnd_right h))

/-- Transfer universal specialization across a proven congruence, using a copy of y in x. -/
theorem gb2_cColSpec (i x y A B : Nat) (hix : i ≠ x) (hy : OldCGB2Proof (cI y cF))
    (hpA : cPureMem A = true) (hp : cPureMem B = true) (hf : cFree x B = false)
    (hc : OldCGB2Proof (cI (cColEq i x y) (cI A B))) :
    OldCGB2Proof (cI (cQ x A) B) := by
  have hd := gb2_cComp (gb2_cColSym i y x) hc
  have he := gb2_cExDed (gb2_cFour x A hpA) (gb2_cVacQuant_neg x B hp hf)
    (gb2_cComp (gb2_cT x A hpA) (OldCGB2Proof.mp (gb2_cSwap _ _ _) hd))
  exact OldCGB2Proof.mp (OldCGB2Proof.mp (gb2_cSwap _ _ _) he) (gb2_cCopy i y x hix hy)


/-- A formula about the raw slot j, obtained from an object predicate at v. -/
def cRep (i j v ξ : Nat) := cEx v (cAnd (cColEq i v j) ξ)

theorem cPureMem_cRep {i j v ξ : Nat} (hp : cPureMem ξ = true) :
    cPureMem (cRep i j v ξ) = true := by
  rw [cRep, cPureMem_cEx, cPureMem_cAnd, cPureMem_cColEq, hp]; rfl

theorem cFree_cRep {i j v ξ u : Nat} (huj : u ≠ j) (hf : cFree u ξ = false) :
    cFree u (cRep i j v ξ) = false := by
  rw [cRep, cFree_cEx]
  by_cases h : u = v
  · rw [ite_eq_left h]
  rw [ite_eq_right h, cFree_cAnd, cFree_cColEq h huj, hf]; rfl

/-- The representation lemma (R). The only predicate-dependent logical hypothesis
    is the transfer of the two instances along equality of their ordinary arguments. -/
theorem gb2_cRepresentative (i j v x ξ φ : Nat) (hiv : i ≠ v) (hvx : v ≠ x) (hvj : v ≠ j)
    (hx : OldCGB2Proof (cI x cF)) (hpξ : cPureMem ξ = true) (hp : cPureMem φ = true) (hf : cFree v φ = false)
    (hc : OldCGB2Proof (cI (cColEq i x v) (cIff φ ξ))) :
    OldCGB2Proof (cI (cColEq i x j) (cIff φ (cRep i j v ξ))) := by
  let G := cColEq i x j
  let H := cColEq i x v
  let D := cAnd (cColEq i v j) ξ
  have hpD : cPureMem D = true := by
    unfold D; rw [cPureMem_cAnd,cPureMem_cColEq,hpξ]; rfl
  have hg : OldCGB2Proof (cI G (cQ v G)) :=
    gb2_cVacQuant v G (cPureMem_cColEq _ _ _) (cFree_cColEq hvx hvj)
  have hl : OldCGB2Proof (cI G (cI φ (cRep i j v ξ))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    refine @cGB2ProvL_exE [φ,G] v H (cEx v D) ?_ (gb2_cEx_neg_vac v D hpD)
      (cGB2ProvL_of_proof (gb2_cCopy i x v hiv hx)) ?_
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact gb2_cVacQuant v _ hp hf
      · rw [List.mem_singleton] at ha; subst a; exact hg
    have hh := cGB2ProvL_head H [φ,G]
    have hφ : cGB2ProvL [H,φ,G] φ := cGB2ProvL_tail (cGB2ProvL_head _ _)
    have hG : cGB2ProvL [H,φ,G] G := cGB2ProvL_tail (cGB2ProvL_tail (cGB2ProvL_head _ _))
    have hξ := cGB2ProvL_mp (gb2_cAnd_left (cGB2ProvL_mp (cGB2ProvL_of_proof hc) hh)) hφ
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExI v D hpD))
      (gb2_cAnd_intro (cGB2ProvL_colTrans (cGB2ProvL_colSym hh) hG) hξ)
  have hr : OldCGB2Proof (cI G (cI (cRep i j v ξ) φ)) := by
    refine gb2_cExDed hg (gb2_cVacQuant_neg v φ hp hf) ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have hd := cGB2ProvL_head D [G]
    have hh := cGB2ProvL_colTrans (cGB2ProvL_tail (a := D) (cGB2ProvL_head G []))
      (cGB2ProvL_colSym (gb2_cAnd_left hd))
    exact cGB2ProvL_mp (gb2_cAnd_right (cGB2ProvL_mp (cGB2ProvL_of_proof hc) hh))
      (gb2_cAnd_right hd)
  exact @cGB2ProvL_imp_intro [] _ _ (gb2_cAnd_intro
    (cGB2ProvL_imp_elim (L := []) hl) (cGB2ProvL_imp_elim (L := []) hr))

/-- Lift only the raw lower premise, with no assumption about the distinguished witness. -/
theorem gb2_cPSLower (i j w y z B φ : Nat) (hpB : cPureMem B = true)
    (hv : OldCGB2Proof (cI φ (cQ j φ)))
    (hr : OldCGB2Proof (cI (cColEq i w j) (cIff φ B))) :
    OldCGB2Proof (cI (cQ j (cI (cAnd (cMt j y) B) (cMt j z)))
      (cI (cAnd (cColMem i j w y) φ) (cColMem i j w z))) := by
  let L := cQ j (cI (cAnd (cMt j y) B) (cMt j z))
  have hpL : cPureMem (cI (cAnd (cMt j y) B) (cMt j z)) = true := by
    simp only [cPureMem_cI,cPureMem_cAnd,cPureMem_cMt,hpB,Bool.and_self]
  let A := cAnd L φ
  let C := cAnd (cColEq i w j) (cMt j y)
  let D := cAnd (cColEq i w j) (cMt j z)
  have ha : OldCGB2Proof (cI A (cI (cEx j C) (cEx j D))) := by
    refine gb2_cExTransport (gb2_cAnd_vac (gb2_cFour j _ hpL) hv) ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have hC := cGB2ProvL_head C [A]
    have hA := cGB2ProvL_tail (a := C) (cGB2ProvL_head A [])
    have hG := gb2_cAnd_left hC
    have hB := cGB2ProvL_mp (gb2_cAnd_left (cGB2ProvL_mp (cGB2ProvL_of_proof hr) hG))
      (gb2_cAnd_right hA)
    have hL := cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cT j _ hpL)) (gb2_cAnd_left hA)
    exact gb2_cAnd_intro hG (cGB2ProvL_mp hL (gb2_cAnd_intro (gb2_cAnd_right hC) hB))
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have hc := cGB2ProvL_head (cAnd (cColMem i j w y) φ) [L]
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ha)
    (gb2_cAnd_intro (cGB2ProvL_tail (cGB2ProvL_head _ _)) (gb2_cAnd_right hc)))
    (gb2_cAnd_left hc)

/-- The raw upper premise alone gives the upper implication for an arbitrary w. -/
theorem gb2_cPSUpper (i j w z B φ : Nat) (hpB : cPureMem B = true)
    (hv : OldCGB2Proof (cI (cI φ cF) (cQ j (cI φ cF))))
    (hr : OldCGB2Proof (cI (cColEq i w j) (cIff φ B))) :
    OldCGB2Proof (cI (cQ j (cI (cMt j z) B)) (cI (cColMem i j w z) φ)) := by
  have hpU : cPureMem (cI (cMt j z) B) = true := by
    rw [cPureMem_cI,cPureMem_cMt,hpB]; rfl
  refine gb2_cExDed (gb2_cFour j _ hpU) hv ?_
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have hc := cGB2ProvL_head (cAnd (cColEq i w j) (cMt j z)) [cQ j (cI (cMt j z) B)]
  have hu := cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cT j (cI (cMt j z) B) hpU))
    (cGB2ProvL_tail (a := cAnd (cColEq i w j) (cMt j z)) (cGB2ProvL_head _ []))
  exact cGB2ProvL_mp (gb2_cAnd_right (cGB2ProvL_mp (cGB2ProvL_of_proof hr)
    (gb2_cAnd_left hc))) (cGB2ProvL_mp hu (gb2_cAnd_right hc))

theorem gb2_cPSPoint (i j t z B τ : Nat)
    (hr : OldCGB2Proof (cI (cColEq i t j) (cIff τ B))) :
    OldCGB2Proof (cI (cColEq i t j) (cI (cI B (cMt j z)) (cI τ (cColMem i j t z)))) := by
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  have hg := cGB2ProvL_tail (a := τ) (cGB2ProvL_tail (a := cI B (cMt j z))
    (cGB2ProvL_head (cColEq i t j) []))
  have hb := cGB2ProvL_mp (gb2_cAnd_left (cGB2ProvL_mp (cGB2ProvL_of_proof hr) hg))
    (cGB2ProvL_head τ _)
  have hpC : cPureMem (cAnd (cColEq i t j) (cMt j z)) = true := by
    rw [cPureMem_cAnd,cPureMem_cColEq,cPureMem_cMt]; rfl
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExI j _ hpC)) (gb2_cAnd_intro hg
    (cGB2ProvL_mp (cGB2ProvL_tail (cGB2ProvL_head _ _)) hb))

def OldcPointed (i j w t y z φ τ : Nat) :=
  cAnd (cQ w (cI (cAnd (cColMem i j w y) φ) (cColMem i j w z)))
    (cAnd (cQ w (cI (cColMem i j w z) φ)) (cI τ (cColMem i j t z)))

theorem cPureMem_OldcPointed {i j w t y z φ τ : Nat} (hp : cPureMem φ = true) (hq : cPureMem τ = true) :
    cPureMem (OldcPointed i j w t y z φ τ) = true := by
  simp only [OldcPointed, cPureMem_cAnd, cPureMem_cQ, cPureMem_cI, cPureMem_cColMem, hp, hq,
    Bool.and_self]

theorem cFree_OldcPointed {i j w t y z φ τ : Nat} (hf : cFree j φ = false) (hg : cFree j τ = false) :
    cFree j (OldcPointed i j w t y z φ τ) = false := by
  have hm : ∀ x y, cFree j (cColMem i j x y) = false := by
    intro x y; rw [cColMem, cFree_cEx, ite_eq_left rfl]
  simp only [OldcPointed, cFree_cAnd, cFree_cQ, cFree_cI, hm, hf, hg, Bool.or_self, ite_self]

/-- The pointed selection principle (PS), given a raw representative B of both instances.
    The two universal conclusions are produced before entering the distinguished context. -/
theorem gb2_OldcPointed (i j w t y z B φ τ : Nat)
    (hij : i ≠ j) (hzj : z ≠ j) (hzy : z ≠ y) (hzt : z ≠ t)
    (hwj : w ≠ j) (hwy : w ≠ y) (hwz : w ≠ z)
    (hy : OldCGB2Proof (cI y cF)) (ht : OldCGB2Proof (cI t cF))
    (hpB : cPureMem B = true) (hzB : cFree z B = false) (hwB : cFree w B = false)
    (hp : cPureMem φ = true) (hq : cPureMem τ = true) (hf : cFree j φ = false) (hg : cFree j τ = false)
    (hrw : OldCGB2Proof (cI (cColEq i w j) (cIff φ B)))
    (hrt : OldCGB2Proof (cI (cColEq i t j) (cIff τ B))) :
    OldCGB2Proof (cEx z (OldcPointed i j w t y z φ τ)) := by
  let G := cColEq i t j
  let S := cSelection z y j B B
  let E := cEx z (OldcPointed i j w t y z φ τ)
  let L := cQ j (cI (cAnd (cMt j y) B) (cMt j z))
  let U := cQ j (cI (cMt j z) B)
  have hl : OldCGB2Proof (cI L (cQ w L)) := by
    refine gb2_cVacQuant w _ ?_ ?_
    · simp only [L, cPureMem_cQ, cPureMem_cI, cPureMem_cAnd, cPureMem_cMt, hpB, Bool.and_self]
    · simp only [L, cFree_cQ, ite_eq_right hwj, cFree_cI, cFree_cAnd, cFree_cMt, hwB,
        natEq_false_of_ne hwy, natEq_false_of_ne hwz, natEq_false_of_ne hwj, Bool.or_self]
  have hu : OldCGB2Proof (cI U (cQ w U)) := by
    refine gb2_cVacQuant w _ ?_ ?_
    · simp only [U, cPureMem_cQ, cPureMem_cI, cPureMem_cMt, hpB, Bool.and_self]
    · simp only [U, cFree_cQ, ite_eq_right hwj, cFree_cI, cFree_cMt, hwB,
        natEq_false_of_ne hwz, natEq_false_of_ne hwj, Bool.or_self]
  have hL := gb2_cComp hl (gb2_cRM w _ _ (gb2_cPSLower i j w y z B φ hpB
    (gb2_cVacQuant j φ hp hf) hrw))
  have hU := gb2_cComp hu (gb2_cRM w _ _ (gb2_cPSUpper i j w z B φ hpB
    (gb2_cVacQuant_neg j φ hp hf) hrw))
  have hP := gb2_cPSPoint i j t z B τ hrt
  have hpP : cPureMem (OldcPointed i j w t y z φ τ) = true := cPureMem_OldcPointed hp hq
  have hpE : cPureMem E = true := (cPureMem_cEx _ _).trans hpP
  have hfE : cFree j E = false := by
    unfold E; rw [cFree_cEx, ite_eq_right hzj.symm, cFree_OldcPointed hf hg]
  have hS : OldCGB2Proof (cEx z S) := gb2_cRawPS j y z B hzy hzj hy hpB hzB
  have hG : OldCGB2Proof (cI G (cQ z G)) :=
    gb2_cVacQuant z G (cPureMem_cColEq _ _ _) (cFree_cColEq hzt hzj)
  refine @cGB2ProvL_exE [] j G E (by simp) (gb2_cVacQuant_neg j E hpE hfE)
    (gb2_cCopy i t j hij ht) ?_
  refine @cGB2ProvL_exE [G] z S E ?_ (gb2_cEx_neg_vac z _ hpP) (cGB2ProvL_of_proof hS) ?_
  · intro c hc; rw [List.mem_singleton] at hc; subst c; exact hG
  have hs := cGB2ProvL_head S [G]
  have hpoint := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hP)
    (cGB2ProvL_tail (a := S) (cGB2ProvL_head G []))) (gb2_cAnd_right (gb2_cAnd_right hs))
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExI z _ hpP))
    (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof hL) (gb2_cAnd_left hs))
      (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof hU) (gb2_cAnd_left (gb2_cAnd_right hs))) hpoint))

/-- (PS) for any three pure instances φ = ψ(w), τ = ψ(t), ξ = ψ(v) with the indicated
    freshness and congruence proofs. No hypothesis about a raw slot representative remains. -/
theorem gb2_OldcPointedOfCongr (i j w t y z v ξ φ τ : Nat)
    (hij : i ≠ j) (hzj : z ≠ j) (hzy : z ≠ y) (hzt : z ≠ t)
    (hwj : w ≠ j) (hwy : w ≠ y) (hwz : w ≠ z)
    (hiv : i ≠ v) (hvj : v ≠ j) (hvw : v ≠ w) (hvt : v ≠ t)
    (hy : OldCGB2Proof (cI y cF)) (ht : OldCGB2Proof (cI t cF)) (hw : OldCGB2Proof (cI w cF))
    (hpξ : cPureMem ξ = true) (hzξ : cFree z ξ = false) (hwξ : cFree w ξ = false)
    (hp : cPureMem φ = true) (hq : cPureMem τ = true)
    (hf : cFree j φ = false) (hg : cFree j τ = false)
    (hvφ : cFree v φ = false) (hvτ : cFree v τ = false)
    (hcw : OldCGB2Proof (cI (cColEq i w v) (cIff φ ξ)))
    (hct : OldCGB2Proof (cI (cColEq i t v) (cIff τ ξ))) :
    OldCGB2Proof (cEx z (OldcPointed i j w t y z φ τ)) :=
  gb2_OldcPointed i j w t y z (cRep i j v ξ) φ τ hij hzj hzy hzt hwj hwy hwz hy ht
    (cPureMem_cRep hpξ) (cFree_cRep hzj hzξ) (cFree_cRep hwj hwξ) hp hq hf hg
    (gb2_cRepresentative i j v w ξ φ hiv hvw hvj hw hpξ hp hvφ hcw)
    (gb2_cRepresentative i j v t ξ τ hiv hvt hvj ht hpξ hq hvτ hct)

#print axioms gb2_cColMemLeft
#print axioms gb2_cColMemRight
#print axioms gb2_cColSpec
#print axioms gb2_cRepresentative
#print axioms gb2_cPSLower
#print axioms gb2_cPSUpper
#print axioms gb2_cPSPoint
#print axioms gb2_OldcPointedOfCongr
end ConjectureMachines.Zf173.Logic
