module

public import PASim

/-! Quotient the definable arithmetic domain by synchronized successor histories.
    The representative used to define each operation is irrelevant to its class. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Space
open scoped Classical

variable (M : Space)

def equiv : Setoid {x : M.U // M.Dom x} where
  r a b := M.Sim a.val b.val
  iseqv := ⟨fun a => a.property.sim,fun h => Sim.symm h,fun h k => Sim.trans h k⟩

abbrev Num := Quotient M.equiv

def cls (x : M.U) (hx : M.Dom x) : M.Num := Quotient.mk _ ⟨x,hx⟩

theorem cls_eq {x y : M.U} {hx : M.Dom x} {hy : M.Dom y} :
    M.cls x hx = M.cls y hy ↔ M.Sim x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem has_rep (n : M.Num) : ∃ a : {u : M.U // M.Dom u}, M.cls a.val a.property = n :=
  Quotient.inductionOn n (fun a => ⟨a,rfl⟩)

noncomputable def rep (n : M.Num) : M.U := (Classical.choose (M.has_rep n)).val

theorem rep_dom (n : M.Num) : M.Dom (M.rep n) := (Classical.choose (M.has_rep n)).property

theorem rep_cls (n : M.Num) : M.cls (M.rep n) (M.rep_dom n) = n :=
  Classical.choose_spec (M.has_rep n)

noncomputable def zero : M.Num :=
  M.cls (Classical.choose M.zero_exists) (Classical.choose_spec M.zero_exists).dom

/-- A total projection, using zero off the domain. -/
noncomputable def val (x : M.U) : M.Num := if h : M.Dom x then M.cls x h else M.zero

theorem val_cls {x : M.U} (h : M.Dom x) : M.val x = M.cls x h := dite_eq_left h

theorem val_rep (n : M.Num) : M.val (M.rep n) = n := (M.val_cls (M.rep_dom n)).trans (M.rep_cls n)

theorem val_eq {x y : M.U} (hx : M.Dom x) (hy : M.Dom y) :
    M.val x = M.val y ↔ M.Sim x y := by rw [M.val_cls hx,M.val_cls hy,M.cls_eq]

theorem rep_sim {x : M.U} (hx : M.Dom x) : M.Sim (M.rep (M.val x)) x :=
  (M.val_eq (M.rep_dom _) hx).mp (M.val_rep _)

theorem val_zero {x : M.U} (hx : M.Zero x) : M.val x = M.zero :=
  (M.val_cls hx.dom).trans (M.cls_eq.mpr (Sim.zero hx (Classical.choose_spec M.zero_exists)))

theorem is_zero {x : M.U} (hx : M.Dom x) (e : M.val x = M.zero) : M.Zero x := by
  obtain ⟨z,hz⟩ := M.zero_exists
  have h := (M.val_eq hz.dom hx).mp ((M.val_zero hz).trans e.symm)
  exact h.zero_right hz

theorem rep_zero : M.Zero (M.rep M.zero) := M.is_zero (M.rep_dom _) (M.val_rep _)

noncomputable def succ (n : M.Num) : M.Num :=
  M.val (Classical.choose (M.next_exists (M.rep n)))

noncomputable def add (m n : M.Num) : M.Num :=
  M.val (Classical.choose (Plus.total (M.rep_dom m) (M.rep_dom n)))

noncomputable def mul (m n : M.Num) : M.Num :=
  M.val (Classical.choose (Times.total (M.rep_dom m) (M.rep_dom n)))

theorem eval_succ {x y : M.U} (hx : M.Dom x) (hn : M.Next x y) :
    M.succ (M.val x) = M.val y := by
  have h := Classical.choose_spec (M.next_exists (M.rep (M.val x)))
  exact (M.val_eq ((M.rep_dom _).next h) (hx.next hn)).mpr ((M.rep_sim hx).step h hn)

theorem eval_add {a x y : M.U} (ha : M.Dom a) (h : M.Plus a x y) :
    M.add (M.val a) (M.val x) = M.val y := by
  have k := Classical.choose_spec (Plus.total (M.rep_dom (M.val a)) (M.rep_dom (M.val x)))
  exact (M.val_eq k.dom.2 h.dom.2).mpr
    (Plus.compare (M.rep_sim ha) (M.rep_sim h.dom.1) k h)

theorem eval_mul {a x y : M.U} (ha : M.Dom a) (h : M.Times a x y) :
    M.mul (M.val a) (M.val x) = M.val y := by
  have k := Classical.choose_spec (Times.total (M.rep_dom (M.val a)) (M.rep_dom (M.val x)))
  exact (M.val_eq k.dom.2 h.dom.2).mpr
    (Times.compare (M.rep_sim ha) (M.rep_sim h.dom.1) k h)

theorem succ_ne_zero (n : M.Num) : M.succ n ≠ M.zero := by
  obtain ⟨y,hy⟩ := M.next_exists (M.rep n)
  have h := M.eval_succ (M.rep_dom n) hy
  rw [M.val_rep] at h
  exact fun e => hy.not_zero (M.is_zero ((M.rep_dom n).next hy) (h.symm.trans e))

theorem succ_inj {m n : M.Num} (e : M.succ m = M.succ n) : m = n := by
  obtain ⟨x,hx⟩ := M.next_exists (M.rep m)
  obtain ⟨y,hy⟩ := M.next_exists (M.rep n)
  have f := M.eval_succ (M.rep_dom m) hx
  have g := M.eval_succ (M.rep_dom n) hy
  rw [M.val_rep] at f g
  have hs := (M.val_eq ((M.rep_dom _).next hx) ((M.rep_dom _).next hy)).mp
    (f.symm.trans (e.trans g))
  have he := (M.val_eq (M.rep_dom m) (M.rep_dom n)).mpr (hs.back hx hy)
  rwa [M.val_rep,M.val_rep] at he

theorem cases_num (n : M.Num) : n = M.zero ∨ ∃ m, M.succ m = n := by
  rcases (M.rep_dom n).local_cases with hz | ⟨p,hp⟩
  · exact .inl ((M.val_rep n).symm.trans (M.val_zero hz))
  exact .inr ⟨M.val p,(M.eval_succ ((M.rep_dom n).down hp.last) hp).trans (M.val_rep n)⟩

theorem add_zero (n : M.Num) : M.add n M.zero = n := by
  have h : M.Plus (M.rep n) (M.rep M.zero) (M.rep n) :=
    Hist.start M.rep_zero (M.rep_dom _) (M.rep_dom _).sim
  simpa only [M.val_rep] using M.eval_add (M.rep_dom n) h

theorem mul_zero (n : M.Num) : M.mul n M.zero = M.zero := by
  have h : M.Times (M.rep n) (M.rep M.zero) (M.rep M.zero) :=
    Hist.start M.rep_zero M.rep_zero.dom M.rep_zero
  simpa only [M.val_rep] using M.eval_mul (M.rep_dom n) h

theorem add_succ (m n : M.Num) : M.add m (M.succ n) = M.succ (M.add m n) := by
  obtain ⟨z,hz⟩ := M.next_exists (M.rep n)
  obtain ⟨y,hy⟩ := Plus.total (M.rep_dom m) (M.rep_dom n)
  obtain ⟨w,hw⟩ := M.next_exists y
  have h₁ := M.eval_succ (M.rep_dom n) hz
  have h₂ := M.eval_add (M.rep_dom m) hy
  have h₃ := M.eval_add (M.rep_dom m) (hy.step hz hw)
  simp only [M.val_rep] at h₁ h₂ h₃
  rw [h₁,h₂,h₃,M.eval_succ hy.dom.2 hw]

theorem mul_succ (m n : M.Num) : M.mul m (M.succ n) = M.add (M.mul m n) m := by
  obtain ⟨z,hz⟩ := M.next_exists (M.rep n)
  obtain ⟨y,hy⟩ := Times.total (M.rep_dom m) (M.rep_dom n)
  obtain ⟨w,hw⟩ := Plus.total hy.dom.2 (M.rep_dom m)
  have h₁ := M.eval_succ (M.rep_dom n) hz
  have h₂ := M.eval_mul (M.rep_dom m) hy
  have h₃ := M.eval_mul (M.rep_dom m) (hy.step hz hw)
  have h₄ := M.eval_add hy.dom.2 hw
  simp only [M.val_rep] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

theorem num_induct (P : M.Num → Prop) (hp : Def1 M (fun x => P (M.val x)))
    (h0 : P M.zero) (hs : ∀ n, P n → P (M.succ n)) (n : M.Num) : P n := by
  rw [← M.val_rep n]
  refine (M.rep_dom n).induct (P := fun x => P (M.val x)) hp ?_ ?_
  · intro a ha; rw [M.val_zero ha]; exact h0
  intro a b ha hb ih
  rw [← M.eval_succ ha hb]; exact hs _ ih

#print axioms succ_inj
#print axioms add_succ
#print axioms mul_succ
#print axioms num_induct
end ConjectureMachines.Zf173.Logic.PAInterp.Space
