module

public import HChain

/-! Arithmetic term model for a consistent set of assumptions. The quotient
    operations follow from the literal capture-checked equality axiom. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Hilb

variable {Γ : List Formula} {a b c d : Expr} {p : Formula} {x : Nat}

theorem T.refl (a : Expr) : T Γ (.eq a a) := proved (.refl _)

theorem T.transfer (h : T Γ (.eq a b)) (p : Formula) (x : Nat)
    (ha : p.safe x a) (hb : p.safe x b) :
    T Γ (p.inst x a) → T Γ (p.inst x b) :=
  (T.mp (proved (.replace ha hb)) h).mp

theorem T.symm (h : T Γ (.eq a b)) : T Γ (.eq b a) := by
  let x := tw a
  have ho : a.omitVar x := t_omit (Nat.le_refl _)
  have f := h.transfer (.eq (.var x) a) x trivial trivial
  simp only [Formula.inst,Expr.sub,ite_true,t_fix ho] at f
  exact f (T.refl _)

theorem T.trans (h : T Γ (.eq a b)) (k : T Γ (.eq b c)) : T Γ (.eq a c) := by
  let x := tw a
  have ho : a.omitVar x := t_omit (Nat.le_refl _)
  have f := k.transfer (.eq a (.var x)) x trivial trivial
  simp only [Formula.inst,Expr.sub,ite_true,t_fix ho] at f
  exact f h

theorem T.congr (h : T Γ (.eq a b)) (t : Expr) (x : Nat) :
    T Γ (.eq (Expr.sub x a t) (Expr.sub x b t)) := by
  let y := max (tw (Expr.sub x a t)) (tw t) + x + 1
  -- Use a fresh copy of the template with the hole at y.
  have hy : (Expr.sub x a t).omitVar y := t_omit (by unfold y; omega)
  have ht : t.omitVar y := t_omit (by unfold y; omega)
  have e (u : Expr) : Expr.sub y u (Expr.sub x (.var y) t) = Expr.sub x u t := by
    generalize y = z at ht ⊢
    clear hy
    induction t with
    | zero => rfl
    | var i =>
      by_cases k : i = x
      · simp [Expr.sub,k]
      simp only [Expr.sub,ite_eq_right k,ite_eq_right (show i ≠ z from ht)]
    | succ _ ih => rw [Expr.sub,Expr.sub,Expr.sub,ih ht]
    | add _ _ ih ik | mul _ _ ih ik => rw [Expr.sub,Expr.sub,Expr.sub,ih ht.1,ik ht.2]
  have f := h.transfer (.eq (Expr.sub x a t) (Expr.sub x (.var y) t)) y trivial trivial
  rw [Formula.inst,Formula.inst,t_fix hy,t_fix hy,e,e] at f
  exact f (T.refl _)

theorem T.succ (h : T Γ (.eq a b)) : T Γ (.eq (.succ a) (.succ b)) := by
  simpa only [Expr.sub,ite_true] using h.congr (.succ (.var 0)) 0

theorem T.add (h : T Γ (.eq a b)) (k : T Γ (.eq c d)) :
    T Γ (.eq (.add a c) (.add b d)) := by
  have hc : c.omitVar (tw c) := t_omit (Nat.le_refl _)
  have hb : b.omitVar (tw b) := t_omit (Nat.le_refl _)
  have f := h.congr (.add (.var (tw c)) c) (tw c)
  have g := k.congr (.add b (.var (tw b))) (tw b)
  simp only [Expr.sub,ite_true,t_fix hc] at f
  simp only [Expr.sub,ite_true,t_fix hb] at g
  exact f.trans g

theorem T.mul (h : T Γ (.eq a b)) (k : T Γ (.eq c d)) :
    T Γ (.eq (.mul a c) (.mul b d)) := by
  have hc : c.omitVar (tw c) := t_omit (Nat.le_refl _)
  have hb : b.omitVar (tw b) := t_omit (Nat.le_refl _)
  have f := h.congr (.mul (.var (tw c)) c) (tw c)
  have g := k.congr (.mul b (.var (tw b))) (tw b)
  simp only [Expr.sub,ite_true,t_fix hc] at f
  simp only [Expr.sub,ite_true,t_fix hb] at g
  exact f.trans g

def eqv (Γ : List Formula) : Setoid Expr where
  r a b := T Γ (.eq a b)
  iseqv := ⟨T.refl,fun h => T.symm h,fun h k => T.trans h k⟩

abbrev Obj (Γ : List Formula) := Quotient (eqv Γ)
def cls (Γ : List Formula) (t : Expr) : Obj Γ := Quotient.mk _ t
def label (Γ : List Formula) (i : Nat) := cls Γ (.var i)

theorem cls_eq : cls Γ a = cls Γ b ↔ T Γ (.eq a b) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

abbrev model (Γ : List Formula) : Arith where
  U := Obj Γ
  zero := cls Γ .zero
  succ := Quotient.lift (fun t => cls Γ (.succ t)) (fun _ _ h => cls_eq.mpr (T.succ h))
  add := fun x y => Quotient.liftOn₂ x y (fun a b => cls Γ (.add a b))
    (fun _ _ _ _ h k => cls_eq.mpr (T.add h k))
  mul := fun x y => Quotient.liftOn₂ x y (fun a b => cls Γ (.mul a b))
    (fun _ _ _ _ h k => cls_eq.mpr (T.mul h k))

theorem eval_cls (Γ : List Formula) (a : Expr) :
    a.eval (model Γ) (label Γ) = cls Γ a := by
  induction a with
  | zero | var => rfl
  | succ _ ih => rw [Expr.eval,ih]; rfl
  | add _ _ ih ik | mul _ _ ih ik => rw [Expr.eval,ih,ik]; rfl

theorem large_label (hc : Cons Γ) (a : Obj Γ) (B : Nat) : ∃ i ≥ B, label Γ i = a := by
  refine Quotient.inductionOn a (fun t => ?_)
  let x := tw t
  let p := Formula.eq (.var x) t
  have ht : t.omitVar x := t_omit (Nat.le_refl _)
  have h : ¬ T Γ (.all x (neg p)) := by
    intro d
    have k : T Γ ((neg p).inst x t) :=
      (T.proved (.spec (P := neg p) (x := x) (t := t) ⟨trivial,trivial⟩)).mp d
    simp only [p,Formula.inst,Expr.sub,ite_true,t_fix ht] at k
    exact (k.mp (T.refl _)).false_of_bot hc
  obtain ⟨i,hi,k⟩ := T.counter h B
  have e : T Γ (p.inst x (.var i)) := (T.proved (.dne _)).mp k
  simp only [p,Formula.inst,Expr.sub,ite_true,t_fix ht] at e
  exact ⟨i,hi,cls_eq.mpr e⟩

#print axioms T.congr
#print axioms eval_cls
#print axioms large_label
end ConjectureMachines.Zf173.Logic.PAInterp.Hilb
