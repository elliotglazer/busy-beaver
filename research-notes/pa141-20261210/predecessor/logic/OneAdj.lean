module

public import OneSingleton

/-! Adjunction for the singleton interpretation. The adjoined object is represented
    by one chosen singleton, with no canonical representative assumption. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.One
open FOFormula Two Two.Deriv

variable {Γ : List FOFormula} {w t y z : Nat}

def rawAdj (y z : Nat) : FOFormula := .all 1 (.iff (.mem 1 z) (.or (.mem 1 y) (.eq 1 3)))
def adjBody (w t y z : Nat) : FOFormula :=
  .iff (belongs w z) (.or (belongs w y) (.eq w t))

private theorem raw_adj_form (hy : Obj y) (hz : Obj z) : Form (rawAdj y z) :=
  Form.iff (φ := .mem 1 z) (hz.diff (a := 1) rfl).symm
    (Form.or (φ := .mem 1 y) (ψ := .eq 1 3) (hy.diff (a := 1) rfl).symm rfl)

private theorem raw_adj_at3 (hy : Obj y) (hz : Obj z) (d : Deriv Γ (rawAdj y z)) :
    Deriv Γ (.mem 3 z) := by
  have h := Deriv.allE (x := 1) (y := 3)
    (φ := .iff (.mem 1 z) (.or (.mem 1 y) (.eq 1 3))) rfl rfl d
  simp only [FOFormula.subst, ite_eq_right hy.ne1, ite_eq_right hz.ne1,
    ite_eq_right (show 3 ≠ 1 by decide)] at h
  exact h.rev (inr (show Form (.mem 3 y) from (hy.diff (a := 3) rfl).symm) (.eqRefl _))

theorem adj_body (hw : Obj w) (ht : Obj t) (hy : Obj y) (hz : Obj z) :
    Deriv [rawAdj y z, sing t 3] (adjBody w t y z) := by
  let R := rawAdj y z
  let S := sing t 3
  let O := FOFormula.or (belongs w y) (.eq w t)
  have hR := head (Γ := [S]) (raw_adj_form hy hz)
  have hS := tail (B := R) (head (Γ := []) (sing_form ht (a := 3) rfl))
  have hU := Deriv.allSelf (x := 1) (φ := .iff (.mem 1 z) (.or (.mem 1 y) (.eq 1 3))) hR
  have h13 : Form (.eq 1 3) := rfl
  have h1y : Form (.mem 1 y) := (hy.diff (a := 1) rfl).symm
  have hwt : Form (.eq w t) := hw.1.trans ht.1.symm
  have hO : Form O := Form.or (belongs_form hw hy) hwt
  have h1 : FreshCtx 1 [R,S] :=
    ((freshNil 1).cons (sing_free ht.ne1.symm (show 1 ≠ 3 by decide))).cons (free_all_self _ _)
  have ho1 : O.hasFree 1 = false := free_or (free_ex_self _ _) (free_eq hw.ne1.symm ht.ne1.symm)
  refine pair (.impI (belongs_form hw hz) ?_) (.impI hO ?_)
  · refine casesEx (head (belongs_form hw hz)) (h1.cons (free_ex_self _ _)) ho1 ?_
    have hA := head (Γ := [belongs w z,R,S]) (witness_form hw hz (a := 1) rfl)
    have hd := hU.tail.tail.fwd hA.right
    refine hd.casesOr ?_ ?_
    · exact inl (exSame 1 (hA.left.tail.pair (head h1y))) hwt
    · have he := sing_change_set hw (a := 1) (b := 3) rfl rfl
        (head (Γ := [witness w z 1, belongs w z,R,S]) h13) hA.left.tail
      exact inr (belongs_form hw hy) (unique hw ht (a := 3) rfl he hS.tail.tail.tail)
  · refine casesOr (head hO) ?_ ?_
    · refine casesEx (head (belongs_form hw hy)) ((h1.cons ho1).cons (free_ex_self _ _))
        (free_ex_self _ _) ?_
      have hA := head (Γ := [belongs w y,O,R,S]) (witness_form hw hy (a := 1) rfl)
      exact exSame 1 (hA.left.pair (hU.tail.tail.tail.rev (inl hA.right h13)))
    · exact belongs_at hw hz (a := 3) rfl
        (sing_change_obj ht hw rfl (head hwt).symmEq hS.tail.tail) (raw_adj_at3 hy hz hR).tail.tail

theorem adjunction (hw : Obj w) (ht : Obj t) (hy : Obj y) (hz : Obj z)
    (hwt : w ≠ t) (hwy : w ≠ y) (hwz : w ≠ z) (hzt : z ≠ t) (hzy : z ≠ y) :
    Deriv Γ (.ex z (.all w (adjBody w t y z))) := by
  have ha : Deriv [sing t 3] (.ex z (rawAdj y z)) :=
    .ax (.adj (hy.diff (a := 1) rfl).symm rfl (hz.1.trans hy.1.symm) (by decide) hzy)
  have h3 : (FOFormula.ex z (.all w (adjBody w t y z))).hasFree 3 = false :=
    free_ex _ (free_all _ (free_iff
      (belongs_free (hw.ne (a := 3) rfl).symm (hz.ne (a := 3) rfl).symm)
      (free_or (belongs_free (hw.ne (a := 3) rfl).symm (hy.ne (a := 3) rfl).symm)
        (free_eq (hw.ne (a := 3) rfl).symm (ht.ne (a := 3) rfl).symm))))
  have hfw : FreshCtx w [rawAdj y z, sing t 3] :=
    ((freshNil w).cons (sing_free hwt (hw.ne (a := 3) rfl))).cons
      (free_all _ (free_iff (free_mem hw.ne1 hwz)
        (free_or (free_mem hw.ne1 hwy) (free_eq hw.ne1 (hw.ne (a := 3) rfl)))))
  apply Deriv.closed
  refine casesEx (singleton ht) (freshNil _) h3 ?_
  refine ha.casesEx ((freshNil _).cons (sing_free hzt (hz.ne (a := 3) rfl))) (free_ex_self _ _) ?_
  exact exSame z (.allI hfw (adj_body hw ht hy hz))

#print axioms adjunction
end ConjectureMachines.Zf173.Logic.One
