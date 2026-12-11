module

public import TwoSyntax

/-!
# Native derivations of the two-sorted set axiom schemes

All formula, variable and freshness conditions in Ax refer to the source language.
In particular separation imposes no restriction on the complexity or parameters of
its formula. The only free occurrence excluded is the output name.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Two

open FOFormula

def emptyCol (w z : Nat) : FOFormula := .ex z (.all w (.not (.mem w z)))
def adjCol (w t y z : Nat) : FOFormula :=
  .ex z (.all w (.iff (.mem w z) (.or (.mem w y) (.eq w t))))
def sepCol (w y z : Nat) (φ : FOFormula) : FOFormula :=
  .ex z (.all w (.iff (.mem w z) (.and (.mem w y) φ)))

inductive Ax : FOFormula → Prop where
  | empty {w z : Nat} (hwz : tag w ≠ tag z) : Ax (emptyCol w z)
  | adj {w t y z : Nat} (hwy : tag w ≠ tag y) (hwt : tag w = tag t) (hzy : tag z = tag y)
      (hrow : w ≠ t) (hout : z ≠ y) : Ax (adjCol w t y z)
  | sep {w y z : Nat} {φ : FOFormula} (hwy : tag w ≠ tag y) (hzy : tag z = tag y)
      (hout : z ≠ y) (hφ : Form φ) (hf : φ.hasFree z = false) : Ax (sepCol w y z φ)

theorem Form.not {φ : FOFormula} (h : Form φ) : Form (.not φ) := ⟨h, trivial⟩
theorem Form.ex {φ : FOFormula} (z : Nat) (h : Form φ) : Form (.ex z φ) := ⟨h.not, trivial⟩
theorem Form.and {φ ψ : FOFormula} (h : Form φ) (k : Form ψ) : Form (.and φ ψ) :=
  ⟨⟨h, k.not⟩, trivial⟩
theorem Form.or {φ ψ : FOFormula} (h : Form φ) (k : Form ψ) : Form (.or φ ψ) := ⟨h.not, k⟩
theorem Form.iff {φ ψ : FOFormula} (h : Form φ) (k : Form ψ) : Form (.iff φ ψ) :=
  Form.and (φ := .imp φ ψ) (ψ := .imp ψ φ) ⟨h,k⟩ ⟨k,h⟩

theorem Ax.form {φ : FOFormula} (h : Ax φ) : Form φ := by
  cases h with
  | empty hwz => exact Form.ex _ (Form.not (φ := .mem _ _) hwz)
  | adj hwy hwt hzy _ _ =>
    apply Form.ex
    apply Form.iff
    · rw [Form, hzy]; exact hwy
    · exact Form.or (φ := .mem _ _) (ψ := .eq _ _) hwy hwt
  | sep hwy hzy _ hφ _ =>
    apply Form.ex
    apply Form.iff
    · rw [Form, hzy]; exact hwy
    · exact Form.and (φ := .mem _ _) hwy hφ

theorem empty_proof {w z : Nat} (hwz : tag w ≠ tag z) :
    OldCGB2Proof (tr (emptyCol w z)) :=
  gb2_cColEmpty (tag w) (tag z) (lab w) (lab z) (lab_ne_tag _ _) (lab_ne_tag _ _)
    (lab_ne (tag_diff hwz))

theorem adj_proof {w t y z : Nat} (hwy : tag w ≠ tag y) (hwt : tag w = tag t)
    (hzy : tag z = tag y) (hrow : w ≠ t) (hout : z ≠ y) :
    OldCGB2Proof (tr (adjCol w t y z)) := by
  let v := fresh w (w+t+y+z)
  have hv : w+t+y+z < v := fresh_gt _ _
  have hzt : z ≠ t := tag_diff (by rw [hzy, ← hwt]; exact hwy.symm)
  have hwz : w ≠ z := tag_diff (by rw [hzy]; exact hwy)
  change OldCGB2Proof (cEx (lab z) (cQ (lab w)
    (cIff (cColMem (tag w) (tag z) (lab w) (lab z))
      (cAdj (tag w) (tag y) (lab w) (lab y) (lab t)))))
  rw [hzy]
  exact gb2_cColAdjunction (tag w) (tag y) (lab w) (lab t) (lab y) (lab z) (lab v)
    hwy (lab_ne_tag _ _) (lab_ne hout) (lab_ne hzt) (lab_ne_tag _ _) (lab_ne (tag_diff hwy))
    (lab_ne hwz) (tag_ne_lab _ _) (lab_ne_tag _ _) (lab_ne (by omega)) (lab_ne (by omega))
    (lab_ne (by omega)) (lab_ne (by omega)) (lab_ne hrow) (tag_ne_lab _ _) (tag_ne_lab _ _)
    (refutable _) (refutable _) (refutable _)

/-- A fresh variable v of the same sort is chosen internally above all names of φ.
    Structural congruence supplies the former transfer hypothesis of gb2_cColSeparation. -/
theorem sep_proof {w y z : Nat} {φ : FOFormula} (hwy : tag w ≠ tag y)
    (hzy : tag z = tag y) (hout : z ≠ y) (hφ : Form φ) (hf : φ.hasFree z = false) :
    OldCGB2Proof (tr (sepCol w y z φ)) := by
  let v := fresh w (w+y+z+φ.freshVar)
  have hv : w+y+z+φ.freshVar < v := fresh_gt _ _
  have hu : φ.usesVar v = false := usesVar_of_ge_freshVar _ (by omega)
  have htag : tag w = tag v := (tag_fresh _ _).symm
  have hwz : w ≠ z := tag_diff (by rw [hzy]; exact hwy)
  have hzw : (φ.subst w v).hasFree z = false := (hasFree_subst_ne hwz.symm (by omega) φ).trans hf
  have hww : (φ.subst w v).hasFree w = false := hasFree_subst_self_false (by omega) φ
  change OldCGB2Proof (cEx (lab z) (cQ (lab w)
    (cIff (cColMem (tag w) (tag z) (lab w) (lab z))
      (cAnd (cColMem (tag w) (tag y) (lab w) (lab y)) (tr φ)))))
  rw [hzy]
  exact gb2_cColSeparation (tag w) (tag y) (lab w) (lab y) (lab z) (lab v)
    (tr φ) (tr (φ.subst w v)) hwy (lab_ne_tag _ _) (lab_ne hout) (lab_ne_tag _ _)
    (lab_ne (tag_diff hwy)) (lab_ne hwz) (tag_ne_lab _ _) (lab_ne_tag _ _)
    (lab_ne (by omega)) (lab_ne (by omega)) (lab_ne (by omega))
    (refutable _) (refutable _) (pure_tr _) (pure_tr _) (tr_free hzw) (tr_free hww)
    (probe_free _ _) (tr_free (hasFree_eq_false_of_usesVar hu))
    (congr hφ htag (hasBound_eq_false_of_usesVar hu))

theorem Ax.compile {φ : FOFormula} (h : Ax φ) : OldCGB2Proof (tr φ) := by
  cases h with
  | empty h => exact empty_proof h
  | adj h1 h2 h3 h4 h5 => exact adj_proof h1 h2 h3 h4 h5
  | sep h1 h2 h3 h4 h5 => exact sep_proof h1 h2 h3 h4 h5

#print axioms Ax.form
#print axioms sep_proof
#print axioms Ax.compile
end ConjectureMachines.Zf173.Logic.Two
