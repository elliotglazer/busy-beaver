module

public import OneSyntax

/-! Singleton existence, uniqueness of the represented element, equality transport,
    and the empty-set scheme in the two-sorted deduction system. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.One
open FOFormula Two Two.Deriv

variable {Γ : List FOFormula} {x y z a b w t : Nat}

theorem sing_at (hx : Obj x) (ha : Odd a) (hw : Obj w) (d : Deriv Γ (sing x a)) :
    Deriv Γ (.iff (.mem w a) (.eq w x)) := by
  have h := Deriv.allE (x := 0) (y := w) hw.1.symm
    (φ := .iff (.mem 0 a) (.eq 0 x)) rfl d
  simp only [FOFormula.subst,
    ite_eq_right ha.ne0, ite_eq_right hx.2] at h
  exact h

theorem unique (hx : Obj x) (hy : Obj y) (ha : Odd a)
    (d : Deriv Γ (sing x a)) (e : Deriv Γ (sing y a)) : Deriv Γ (.eq x y) :=
  (sing_at hy ha hx e).fwd ((sing_at hx ha hx d).rev (.eqRefl x))

theorem sing_change_obj (hx : Obj x) (hy : Obj y) (ha : Odd a)
    (e : Deriv Γ (.eq x y)) (d : Deriv Γ (sing x a)) : Deriv Γ (sing y a) := by
  have hb : (sing x a).hasBound y = false := by
    simp only [sing, FOFormula.iff, FOFormula.and, FOFormula.not, hasBound,
      natEq_false_of_ne hy.2, Bool.or_self]
  have h := (Deriv.impE (.eqCongr (sing_form hx ha) e.form hb) e).fwd d
  simp only [sing, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.subst,
    ite_eq_right hx.2.symm, ite_eq_right (hx.ne ha).symm] at h
  exact h

theorem sing_change_set (hx : Obj x) (ha : Odd a) (hb : Odd b)
    (e : Deriv Γ (.eq a b)) (d : Deriv Γ (sing x a)) : Deriv Γ (sing x b) := by
  have hc : (sing x a).hasBound b = false := by
    simp only [sing, FOFormula.iff, FOFormula.and, FOFormula.not, hasBound,
      natEq_false_of_ne hb.ne0, Bool.or_self]
  have h := (Deriv.impE (.eqCongr (sing_form hx ha) e.form hc) e).fwd d
  simp only [sing, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.subst,
    ite_eq_right ha.ne0.symm, ite_eq_right (hx.ne ha)] at h
  exact h

theorem belongs_at (hx : Obj x) (hy : Obj y) (ha : Odd a)
    (d : Deriv Γ (sing x a)) (e : Deriv Γ (.mem a y)) : Deriv Γ (belongs x y) := by
  have hb : (witness x y 1).hasBound a = false := by
    simp only [witness, sing, FOFormula.iff, FOFormula.and, FOFormula.not, hasBound,
      natEq_false_of_ne ha.ne0, Bool.or_self]
  refine Deriv.exAt (witness_form hx hy (a := 1) rfl) (show tag 1 = tag a from Eq.symm ha) hb ?_
  simp only [witness, sing, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.subst,
    ite_eq_right (show 0 ≠ 1 by decide), ite_eq_right hx.ne1, ite_eq_right hy.ne1]
  exact d.pair e

theorem belongs_left (hx : Obj x) (hy : Obj y) (hz : Obj z) :
    Deriv Γ (.imp (.eq x y) (.imp (belongs x z) (belongs y z))) := by
  have he : Form (.eq x y) := hx.1.trans hy.1.symm
  have hf := ((freshNil 1).cons (free_eq hx.ne1.symm hy.ne1.symm)).cons
    (free_ex_self 1 (witness x z 1))
  apply Deriv.closed
  refine .impI he (.impI (belongs_form hx hz) (Deriv.casesEx (head (belongs_form hx hz))
    hf (free_ex_self 1 _) ?_))
  have h := head (Γ := [belongs x z,.eq x y]) (witness_form hx hz (a := 1) rfl)
  exact exSame 1 ((sing_change_obj hx hy rfl (head he).tail.tail h.left).pair h.right)

theorem belongs_right (hx : Obj x) (hy : Obj y) (hz : Obj z) :
    Deriv Γ (.imp (.eq x y) (.imp (belongs z x) (belongs z y))) := by
  have he : Form (.eq x y) := hx.1.trans hy.1.symm
  have hf := ((freshNil 1).cons (free_eq hx.ne1.symm hy.ne1.symm)).cons
    (free_ex_self 1 (witness z x 1))
  apply Deriv.closed
  refine .impI he (.impI (belongs_form hz hx) (Deriv.casesEx (head (belongs_form hz hx))
    hf (free_ex_self 1 _) ?_))
  have h := head (Γ := [belongs z x,.eq x y]) (witness_form hz hx (a := 1) rfl)
  exact exSame 1 (h.left.pair (.impE (.impE (.eqMemR he (hx.diff (a := 1) rfl).symm)
    (head he).tail.tail) h.right))

/-- Make an odd singleton in slot 3 by adjoining x to an empty column in slot 5. -/
theorem singleton (hx : Obj x) : Deriv Γ (.ex 3 (sing x 3)) := by
  let E := FOFormula.all 0 (.not (.mem 0 5))
  let S := FOFormula.all 0 (.iff (.mem 0 3) (.or (.mem 0 5) (.eq 0 x)))
  have hE : Deriv [] (.ex 5 E) := .ax (.empty (by decide))
  have hS : Deriv [E] (.ex 3 S) :=
    .ax (.adj (by decide) hx.1.symm rfl hx.2.symm (by decide))
  have he : Form E := hE.form.1.1
  have hs : Form S := hS.form.1.1
  have hx5 : 5 ≠ x := (hx.ne (a := 5) rfl).symm
  have he3 : E.hasFree 3 = false := rfl
  have h0 := ((freshNil 0).cons (free_all_self _ (.not (.mem 0 5)))).cons
    (free_all_self 0 (.iff (.mem 0 3) (.or (.mem 0 5) (.eq 0 x))))
  apply Deriv.closed
  refine hE.casesEx (freshNil _) (free_ex _ (sing_free hx5 (by decide))) ?_
  refine hS.casesEx ((freshNil _).cons he3) (free_ex_self _ _) ?_
  refine exSame 3 (.allI h0 ?_)
  have hu := Deriv.allSelf (x := 0) (φ := .iff (.mem 0 3) (.or (.mem 0 5) (.eq 0 x)))
    (head (Γ := [E]) hs)
  have hn : Deriv [S,E] (.not (.mem 0 5)) := .allSelf (head he).tail
  have h03 : Form (.mem 0 3) := (show tag 0 ≠ tag 3 from by decide)
  have h05 : Form (.mem 0 5) := (show tag 0 ≠ tag 5 from by decide)
  have h0x : Form (.eq 0 x) := hx.1.symm
  exact pair (.impI h03 (.impE (hu.tail.fwd (head h03)) hn.tail))
    (.impI h0x (hu.tail.rev (inr h05 (head h0x))))

theorem empty (hw : Obj w) (hz : Obj z) (hwz : w ≠ z) :
    Deriv Γ (.ex z (.all w (.not (belongs w z)))) := by
  let E := FOFormula.all 1 (.not (.mem 1 z))
  have hE : Deriv [] (.ex z E) := .ax (.empty (hz.diff (a := 1) rfl).symm)
  have he : Form E := hE.form.1.1
  have hf : FreshCtx w [E] := (freshNil _).cons (free_all _ (free_neg (free_mem hw.ne1 hwz)))
  have h1 : FreshCtx 1 [belongs w z,E] :=
    ((freshNil _).cons (free_all_self _ _)).cons (free_ex_self _ _)
  apply Deriv.closed
  refine hE.casesEx (freshNil _) (free_ex_self _ _) (.exSame z (.allI hf
    (.impI (belongs_form hw hz) (casesEx (head (belongs_form hw hz)) h1 rfl ?_))))
  exact .impE (.allSelf (head he).tail.tail) (head (witness_form hw hz (a := 1) rfl)).right

#print axioms unique
#print axioms singleton
#print axioms belongs_left
#print axioms belongs_right
#print axioms empty
end ConjectureMachines.Zf173.Logic.One
