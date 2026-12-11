module

public import modalColumns

/-!
# Native proofs of empty columns, separation and adjunction

All results are uniform in the two probe labels. The source, point and generic row
labels are refutable formula codes. A fresh object label can be chosen using cObj.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic

def cObj (n : Nat) := cI (cQ n 0) cF

theorem cObj_gt (n : Nat) : n < cObj n :=
  Nat.lt_trans (right_lt_cQ n _) (left_lt_cI _ _)

theorem cObj_inj {n m : Nat} (h : cObj n = cObj m) : n = m := by
  unfold cObj cI at h
  have e : cPair (cQ n 0) cF = cPair (cQ m 0) cF := by omega
  have ee := congrArg cUnpair e
  simp only [cUnpair_cPair, Prod.mk.injEq] at ee
  have e' := ee.1
  unfold cQ at e'
  have f : cPair 0 n = cPair 0 m := by omega
  have ff := congrArg cUnpair f
  simp only [cUnpair_cPair, Prod.mk.injEq] at ff
  exact ff.2

theorem gb2_cObj (n : Nat) : OldCGB2Proof (cI (cObj n) cF) :=
  OldCGB2Proof.mp (gb2_cDni _) (OldCGB2Proof.gen n OldCGB2Proof.ax0)

theorem gb2_cIffRefl (a : Nat) : OldCGB2Proof (cIff a a) :=
  @gb2_cAnd_intro [] _ _ (gb2_cId _) (gb2_cId _)

theorem cGB2ProvL_impCongr {L : List Nat} {a b c d : Nat}
    (ha : cGB2ProvL L (cI b a)) (hc : cGB2ProvL L (cI c d)) :
    cGB2ProvL L (cI (cI a c) (cI b d)) :=
  cGB2ProvL_imp_intro (cGB2ProvL_comp (cGB2ProvL_comp (cGB2ProvL_tail ha)
    (cGB2ProvL_head _ _)) (cGB2ProvL_tail hc))

theorem cGB2ProvL_iffImp {L : List Nat} {a b c d : Nat}
    (h1 : cGB2ProvL L (cIff a b)) (h2 : cGB2ProvL L (cIff c d)) :
    cGB2ProvL L (cIff (cI a c) (cI b d)) :=
  gb2_cAnd_intro (cGB2ProvL_impCongr (gb2_cAnd_right h1) (gb2_cAnd_left h2))
    (cGB2ProvL_impCongr (gb2_cAnd_left h1) (gb2_cAnd_right h2))

theorem cGB2ProvL_iffAnd {L : List Nat} {a b c d : Nat}
    (h1 : cGB2ProvL L (cIff a b)) (h2 : cGB2ProvL L (cIff c d)) :
    cGB2ProvL L (cIff (cAnd a c) (cAnd b d)) :=
  cGB2ProvL_iffImp (cGB2ProvL_iffImp h1 (cGB2ProvL_iffImp h2
    (cGB2ProvL_of_proof (gb2_cIffRefl _)))) (cGB2ProvL_of_proof (gb2_cIffRefl _))

theorem cGB2ProvL_iffColMem {L : List Nat} {i j x v : Nat} (y : Nat)
    (hjx : j ≠ x) (hjv : j ≠ v) (h : cGB2ProvL L (cColEq i x v)) :
    cGB2ProvL L (cIff (cColMem i j x y) (cColMem i j v y)) :=
  gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColMemLeft _ _ _ _ y hjx hjv)) h)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColMemLeft _ _ _ _ y hjv hjx)) (cGB2ProvL_colSym h))

theorem cGB2ProvL_iffColEq {L : List Nat} {i x v : Nat} (t : Nat)
    (h : cGB2ProvL L (cColEq i x v)) :
    cGB2ProvL L (cIff (cColEq i x t) (cColEq i v t)) :=
  gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColTrans _ _ _ t)) (cGB2ProvL_colSym h))
    (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cColTrans _ _ _ t)) h)

/-- No source object or ordinary predicate instances are needed to make an empty column. -/
theorem gb2_cColEmpty (i j w z : Nat) (hzj : z ≠ j) (hwj : w ≠ j) (hwz : w ≠ z) :
    OldCGB2Proof (cEx z (cQ w (cI (cColMem i j w z) cF))) := by
  let U := cQ j (cI (cMt j z) cF)
  have hu : OldCGB2Proof (cI U (cQ w U)) := by
    refine gb2_cVacQuant w _ ?_ ?_
    · simp only [U, cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, Bool.and_self]
    · simp only [U, cFree_cQ, ite_eq_right hwj, cFree_cI, cFree_cMt, cFree_cF,
        natEq_false_of_ne hwz, natEq_false_of_ne hwj, Bool.or_self]
  have hr : OldCGB2Proof (cI (cColEq i w j) (cIff cF cF)) :=
    OldCGB2Proof.mp (gb2_cK _ _) (gb2_cIffRefl _)
  have hU := gb2_cComp hu (gb2_cRM w _ _ (gb2_cPSUpper i j w z cF cF cPureMem_cF
    (gb2_cVacQuant_neg j _ cPureMem_cF (cFree_cF _)) hr))
  have h := gb2_cSelectPad z (z+1) cF j (Nat.lt_succ_self z) hzj cPureMem_cF (cFree_cF z)
  exact OldCGB2Proof.mp (gb2_cExRM z (gb2_cComp (gb2_cAnd_elimR _ _)
    (gb2_cComp (gb2_cAnd_elimL _ _) hU))) h

private theorem gb2_cSepAux (a b : Nat) : OldCGB2Proof (cI (cAnd a b) (cAnd a (cAnd a b))) := by
  have h := cGB2ProvL_head (cAnd a b) []
  exact @cGB2ProvL_imp_intro [] _ _ (gb2_cAnd_intro (gb2_cAnd_left h) h)

/-- ψ(w), ψ(v) need only be pure, fresh as specified, and transferable along G_i(w,v). -/
theorem gb2_cColSeparation (i j w y z v ψ χ : Nat)
    (hij : i ≠ j) (hzj : z ≠ j) (hzy : z ≠ y) (hwj : w ≠ j) (hwy : w ≠ y)
    (hwz : w ≠ z) (hiv : i ≠ v) (hvj : v ≠ j) (hvw : v ≠ w) (hvy : v ≠ y) (hzv : z ≠ v)
    (hy : OldCGB2Proof (cI y cF)) (hw : OldCGB2Proof (cI w cF))
    (hp : cPureMem ψ = true) (hq : cPureMem χ = true)
    (hzχ : cFree z χ = false) (hwχ : cFree w χ = false)
    (hjψ : cFree j ψ = false) (hvψ : cFree v ψ = false)
    (hc : OldCGB2Proof (cI (cColEq i w v) (cIff ψ χ))) :
    OldCGB2Proof (cEx z (cQ w (cIff (cColMem i j w z) (cAnd (cColMem i j w y) ψ)))) := by
  let X := cColMem i j w y
  let Y := cColMem i j w z
  let φ := cAnd X ψ
  let ξ := cAnd (cColMem i j v y) χ
  have hpφ : cPureMem φ = true := by unfold φ X; rw [cPureMem_cAnd, cPureMem_cColMem, hp]; rfl
  have hpξ : cPureMem ξ = true := by unfold ξ; rw [cPureMem_cAnd, cPureMem_cColMem, hq]; rfl
  have hfξ : cFree z ξ = false := by
    unfold ξ; rw [cFree_cAnd, cFree_cColMem hzv hzy, hzχ]; rfl
  have hgξ : cFree w ξ = false := by
    unfold ξ; rw [cFree_cAnd, cFree_cColMem hvw.symm hwy, hwχ]; rfl
  have hfφ : cFree j φ = false := by
    unfold φ X cColMem; rw [cFree_cAnd, cFree_cEx, ite_eq_left rfl, hjψ]; rfl
  have hgφ : cFree v φ = false := by
    unfold φ X; rw [cFree_cAnd, cFree_cColMem hvw hvy, hvψ]; rfl
  have hco : OldCGB2Proof (cI (cColEq i w v) (cIff φ ξ)) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_iffAnd
      (cGB2ProvL_iffColMem y hwj.symm hvj.symm (cGB2ProvL_head _ _)) ?_)
    exact cGB2ProvL_imp_elim (L := []) hc
  have h := gb2_OldcPointedOfCongr i j w w y z v ξ φ φ hij hzj hzy hwz.symm hwj hwy hwz
    hiv hvj hvw hvw hy hw hw hpξ hfξ hgξ hpφ hpφ hfφ hfφ hgφ hgφ hco hco
  let P := OldcPointed i j w w y z φ φ
  have hP := cGB2ProvL_head P []
  have hL := gb2_cRM w _ _ (OldCGB2Proof.mp (gb2_cB _ _ Y) (gb2_cSepAux X ψ))
  refine OldCGB2Proof.mp (gb2_cExRM z (@cGB2ProvL_imp_intro [] _ _ ?_)) h
  exact cGB2ProvL_qmp (cGB2ProvL_qmp (cGB2ProvL_of_proof
    (OldCGB2Proof.gen w (gb2_cAnd_intro2 (cI Y φ) (cI φ Y)))) (gb2_cAnd_left (gb2_cAnd_right hP)))
    (cGB2ProvL_mp (cGB2ProvL_of_proof hL) (gb2_cAnd_left hP))


/-- The disjunctive predicate N(x,y) ∨ G(x,t). -/
def cAdj (i j x y t : Nat) := cI (cI (cColMem i j x y) cF) (cColEq i x t)

theorem cPureMem_cAdj (i j x y t : Nat) : cPureMem (cAdj i j x y t) = true := by
  simp only [cAdj, cPureMem_cI, cPureMem_cColEq, cPureMem_cColMem, cPureMem_cF, Bool.and_self]

theorem cFree_cAdj {u i j x y t : Nat} (hux : u ≠ x) (huy : u ≠ y) (hut : u ≠ t) :
    cFree u (cAdj i j x y t) = false := by
  rw [cAdj, cFree_cI, cFree_cI, cFree_cColMem hux huy, cFree_cF, cFree_cColEq hux hut]; rfl

theorem gb2_cAdjCongr (i j x y t v : Nat) (hjx : j ≠ x) (hjv : j ≠ v) :
    OldCGB2Proof (cI (cColEq i x v) (cIff (cAdj i j x y t) (cAdj i j v y t))) := by
  have h := cGB2ProvL_head (cColEq i x v) []
  exact @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_iffImp
    (cGB2ProvL_iffImp (cGB2ProvL_iffColMem y hjx hjv h) (cGB2ProvL_of_proof (gb2_cIffRefl _)))
    (cGB2ProvL_iffColEq t h))

private theorem gb2_cAdjAux (X E Y : Nat) :
    OldCGB2Proof (cI (cI (cAnd X (cI (cI X cF) E)) Y)
      (cI (cI E Y) (cI (cI (cI X cF) E) Y))) := by
  let O := cI (cI X cF) E
  let D := cI (cAnd X O) Y
  let L := [cI Y cF,O,cI E Y,D]
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro
    (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne Y)) (cGB2ProvL_imp_intro ?_))))
  have hn : cGB2ProvL L (cI Y cF) := cGB2ProvL_head _ _
  have ho : cGB2ProvL L O := cGB2ProvL_tail (cGB2ProvL_head _ _)
  have he : cGB2ProvL L (cI E Y) := cGB2ProvL_tail (cGB2ProvL_tail (cGB2ProvL_head _ _))
  have hd : cGB2ProvL L D :=
    cGB2ProvL_tail (cGB2ProvL_tail (cGB2ProvL_tail (cGB2ProvL_head _ _)))
  have hnx : cGB2ProvL L (cI X cF) := cGB2ProvL_imp_intro
    (cGB2ProvL_mp (cGB2ProvL_tail hn) (cGB2ProvL_mp (cGB2ProvL_tail hd)
      (gb2_cAnd_intro (cGB2ProvL_head _ _) (cGB2ProvL_tail ho))))
  exact cGB2ProvL_mp hn (cGB2ProvL_mp he (cGB2ProvL_mp ho hnx))

/-- Exact adjunction, with no predicate-congruence premise. The point clause at t yields
    N(t,z) and then G(w,t) → N(w,z), independently of the raw choice of representative. -/
theorem gb2_cColAdjunction (i j w t y z v : Nat)
    (hij : i ≠ j) (hzj : z ≠ j) (hzy : z ≠ y) (hzt : z ≠ t)
    (hwj : w ≠ j) (hwy : w ≠ y) (hwz : w ≠ z)
    (hiv : i ≠ v) (hvj : v ≠ j) (hvw : v ≠ w) (hvt : v ≠ t)
    (hvy : v ≠ y) (hzv : z ≠ v) (hwt : w ≠ t) (hjt : j ≠ t) (hjy : j ≠ y)
    (hy : OldCGB2Proof (cI y cF)) (ht : OldCGB2Proof (cI t cF)) (hw : OldCGB2Proof (cI w cF)) :
    OldCGB2Proof (cEx z (cQ w (cIff (cColMem i j w z) (cAdj i j w y t)))) := by
  let X := cColMem i j w y
  let Y := cColMem i j w z
  let E := cColEq i w t
  let φ := cAdj i j w y t
  let τ := cAdj i j t y t
  let ξ := cAdj i j v y t
  let P := OldcPointed i j w t y z φ τ
  have h : OldCGB2Proof (cEx z P) :=
    gb2_OldcPointedOfCongr i j w t y z v ξ φ τ hij hzj hzy hzt hwj hwy hwz hiv hvj hvw hvt
      hy ht hw (cPureMem_cAdj _ _ _ _ _) (cFree_cAdj hzv hzy hzt)
      (cFree_cAdj hvw.symm hwy hwt) (cPureMem_cAdj _ _ _ _ _) (cPureMem_cAdj _ _ _ _ _)
      (cFree_cAdj hwj.symm hjy hjt) (cFree_cAdj hjt hjy hjt)
      (cFree_cAdj hvw hvy hvt) (cFree_cAdj hvt hvy hvt)
      (gb2_cAdjCongr _ _ _ _ _ _ hwj.symm hvj.symm) (gb2_cAdjCongr _ _ _ _ _ _ hjt hvj.symm)
  have hc := OldCGB2Proof.mp (gb2_cSwap _ _ _) (gb2_cComp (gb2_cColSym i w t)
    (gb2_cColMemLeft i j t w z hjt hwj.symm))
  have hv := gb2_cVacQuant w (cColMem i j t z) (cPureMem_cColMem _ _ _ _) (cFree_cColMem hwt hwz)
  have he := gb2_cComp hv (gb2_cRM w _ _ hc)
  have ht0 : OldCGB2Proof τ := OldCGB2Proof.mp (gb2_cK _ _) (gb2_cColRefl i t)
  have hP := cGB2ProvL_head P []
  have hpoint := cGB2ProvL_mp (gb2_cAnd_right (gb2_cAnd_right hP)) (cGB2ProvL_of_proof ht0)
  have hE := cGB2ProvL_mp (cGB2ProvL_of_proof he) hpoint
  have hL := cGB2ProvL_qmp (cGB2ProvL_qmp (cGB2ProvL_of_proof
    (OldCGB2Proof.gen w (gb2_cAdjAux X E Y))) (gb2_cAnd_left hP)) hE
  refine OldCGB2Proof.mp (gb2_cExRM z (@cGB2ProvL_imp_intro [] _ _ ?_)) h
  exact cGB2ProvL_qmp (cGB2ProvL_qmp (cGB2ProvL_of_proof
    (OldCGB2Proof.gen w (gb2_cAnd_intro2 (cI Y φ) (cI φ Y)))) (gb2_cAnd_left (gb2_cAnd_right hP))) hL

#print axioms cObj_inj
#print axioms gb2_cObj
#print axioms gb2_cColEmpty
#print axioms gb2_cColSeparation
#print axioms gb2_cColAdjunction
end ConjectureMachines.Zf173.Logic
