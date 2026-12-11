module

public import OneSingleton

/-! Separation by retaining exactly the old singleton witnesses whose represented
    element satisfies the predicate. The input may bind the row variable internally. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.One
open FOFormula Two Two.Deriv

variable {Γ : List FOFormula} {w y z v : Nat} {φ ψ : FOFormula}

def crit (w v : Nat) (ψ : FOFormula) : FOFormula :=
  .ex v (.and (sing v 1) (ψ.subst w v))

theorem crit_form (hw : Obj w) (hv : Obj v) (hp : Form ψ) : Form (crit w v ψ) :=
  Form.ex _ (Form.and (sing_form hv rfl) (hp.subst (hw.1.trans hv.1.symm)))

theorem crit_row_free (hw : Obj w) (hwv : w ≠ v) :
    (crit w v ψ).hasFree w = false :=
  free_ex _ (free_and (sing_free hwv hw.ne1) (hasFree_subst_self_false hwv _))

theorem crit_out_free (hz : Obj z) (hzw : z ≠ w) (hzv : z ≠ v)
    (h : ψ.hasFree z = false) : (crit w v ψ).hasFree z = false :=
  free_ex _ (free_and (sing_free hzv hz.ne1) ((hasFree_subst_ne hzw hzv ψ).trans h))

private theorem crit_intro (hw : Obj w) (hv : Obj v) (hp : Form ψ) (hb : ψ.hasBound w = false)
    (hu : ψ.usesVar v = false) (d : Deriv Γ (sing w 1)) (e : Deriv Γ ψ) :
    Deriv Γ (crit w v ψ) := by
  let A := FOFormula.and (sing v 1) (ψ.subst w v)
  have ha : Form A := Form.and (sing_form hv rfl) (hp.subst (hw.1.trans hv.1.symm))
  have hba : A.hasBound w = false := by
    simp only [A, sing, FOFormula.iff, FOFormula.and, FOFormula.not, hasBound,
      hasBound_subst, hb, natEq_false_of_ne hw.2, Bool.or_self]
  have hs : (sing v 1).subst v w = sing w 1 := by
    simp only [sing, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.subst,
      ite_eq_right hv.2.symm, ite_eq_right hv.ne1.symm, ite_true]
  have hc : A.subst v w = FOFormula.and (sing w 1) ψ := by
    change FOFormula.and ((sing v 1).subst v w) ((ψ.subst w v).subst v w) = _
    rw [hs, subst_subst_cancel ψ hu]
  refine Deriv.exAt ha (hv.1.trans hw.1.symm) hba ?_
  rw [hc]; exact d.pair e

private theorem crit_elim (hw : Obj w) (hv : Obj v) (hp : Form ψ) (hvw : v ≠ w)
    (hu : ψ.usesVar v = false) :
    Deriv [crit w v ψ, sing w 1] ψ := by
  let A := FOFormula.and (sing v 1) (ψ.subst w v)
  let S := sing w 1
  let C := crit w v ψ
  have hs : Form S := sing_form hw rfl
  have ha : Form A := Form.and (sing_form hv rfl) (hp.subst (hw.1.trans hv.1.symm))
  have hc : Form C := Form.ex v ha
  have hf : FreshCtx v [C,S] :=
    ((freshNil v).cons (sing_free hvw hv.ne1)).cons (free_ex_self _ _)
  refine casesEx (head hc) hf (hasFree_eq_false_of_usesVar hu) ?_
  have hA := head (Γ := [C,S]) ha
  have hE := unique hw hv rfl (head hs).tail.tail hA.left
  have hI := Deriv.impE (.eqCongr hp (hw.1.trans hv.1.symm) (hasBound_eq_false_of_usesVar hu)) hE
  exact hI.rev hA.right

/-- Even if φ binds w internally, the criterion using the cleaned matrix is equivalent
    to φ in the presence of a singleton witness. -/
theorem crit_iff (hw : Obj w) (hv : Obj v) (hp : Form φ) (hvw : v ≠ w)
    (hu : (clean w φ).usesVar v = false) (d : Deriv Γ (sing w 1)) :
    Deriv Γ (.iff φ (crit w v (clean w φ))) := by
  have hc := clean_form w hp
  have h : Deriv Γ (.iff φ (clean w φ)) := .rename w hp
  have he : Deriv [] (.imp (sing w 1) (.imp (crit w v (clean w φ)) (clean w φ))) :=
    .impI d.form (.impI (crit_form hw hv hc) (crit_elim hw hv hc hvw hu))
  exact pair (.impI hp (crit_intro hw hv hc (clean_bound w w φ (Nat.le_refl _)) hu
    d.tail (h.tail.fwd (head hp))))
    (.impI (crit_form hw hv hc) (h.tail.rev
      (.impE (tail (.impE he.closed d)) (head (crit_form hw hv hc)))))

def rawSep (y z : Nat) (C : FOFormula) : FOFormula :=
  .all 1 (.iff (.mem 1 z) (.and (.mem 1 y) C))

def sepBody (w y z : Nat) (φ : FOFormula) : FOFormula :=
  .iff (belongs w z) (.and (belongs w y) φ)

theorem sep_body (hw : Obj w) (hy : Obj y) (hz : Obj z) (hv : Obj v)
    (hp : Form φ) (h1 : φ.hasFree 1 = false) (hvw : v ≠ w)
    (hu : (clean w φ).usesVar v = false) :
    Deriv [rawSep y z (crit w v (clean w φ))] (sepBody w y z φ) := by
  let C := crit w v (clean w φ)
  let R := rawSep y z C
  let D := FOFormula.and (belongs w y) φ
  have hc : Form C := crit_form hw hv (clean_form w hp)
  have hr : Form R := Form.iff (φ := .mem 1 z) (hz.diff (a := 1) rfl).symm
    (Form.and (φ := .mem 1 y) (hy.diff (a := 1) rfl).symm hc)
  have hd : Form D := Form.and (belongs_form hw hy) hp
  have hU := Deriv.allSelf (x := 1) (φ := .iff (.mem 1 z) (.and (.mem 1 y) C))
    (head (Γ := []) hr)
  have hf : FreshCtx 1 [R] := (freshNil _).cons (free_all_self _ _)
  have hfd : D.hasFree 1 = false := free_and (free_ex_self _ _) h1
  refine pair (.impI (belongs_form hw hz) ?_) (.impI hd ?_)
  · refine casesEx (head (belongs_form hw hz)) (hf.cons (free_ex_self _ _)) hfd ?_
    have hA := head (Γ := [belongs w z,R]) (witness_form hw hz (a := 1) rfl)
    have he := hU.tail.tail.fwd hA.right
    have hI := crit_iff hw hv hp hvw hu hA.left
    exact pair (exSame 1 (hA.left.pair he.left)) (hI.rev he.right)
  · refine casesEx (head hd).left (hf.cons hfd) (free_ex_self _ _) ?_
    have hA := head (Γ := [D,R]) (witness_form hw hy (a := 1) rfl)
    have hI := crit_iff hw hv hp hvw hu hA.left
    have he := hU.tail.tail.rev (hA.right.pair (hI.fwd (head hd).right.tail))
    exact exSame 1 (hA.left.pair he)

/-- Separation for every well-formed two-sort predicate that omits the witness slot
    and output freely. In particular this applies to every lifted one-sort predicate. -/
theorem separation (hw : Obj w) (hy : Obj y) (hz : Obj z)
    (hwy : w ≠ y) (hwz : w ≠ z) (hzy : z ≠ y)
    (hp : Form φ) (h1 : φ.hasFree 1 = false) (hf : φ.hasFree z = false) :
    Deriv Γ (.ex z (.all w (sepBody w y z φ))) := by
  let B := w + z + (clean w φ).freshVar
  let v := o B
  have hv : Obj v := obj _
  have hvw : v ≠ w := by unfold v o B; omega
  have hzv : z ≠ v := by unfold v o B; omega
  have hu : (clean w φ).usesVar v = false := usesVar_of_ge_freshVar _ (by unfold v o B; omega)
  let C := crit w v (clean w φ)
  have hcz : C.hasFree z = false :=
    crit_out_free hz hwz.symm hzv ((clean_free w z φ).trans hf)
  have hcw : C.hasFree w = false := crit_row_free hw hvw.symm
  have hR : Deriv [] (.ex z (rawSep y z C)) :=
    .ax (.sep (hy.diff (a := 1) rfl).symm (hz.1.trans hy.1.symm) hzy
      (crit_form hw hv (clean_form w hp)) hcz)
  have hfw : FreshCtx w [rawSep y z C] :=
    (freshNil _).cons (free_all _ (free_iff (free_mem hw.ne1 hwz)
      (free_and (free_mem hw.ne1 hwy) hcw)))
  apply Deriv.closed
  exact hR.casesEx (freshNil _) (free_ex_self _ _)
    (exSame z (.allI hfw (sep_body hw hy hz hv hp h1 hvw hu)))

#print axioms crit_iff
#print axioms separation
end ConjectureMachines.Zf173.Logic.One
