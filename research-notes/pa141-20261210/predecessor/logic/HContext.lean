module

public import PAHilbert

/-! Local contexts over the literal arithmetic Hilbert calculus.
    Generalization has the ordinary free-variable restriction under assumptions. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Hilb

abbrev neg (p : Formula) := Formula.imp p .bot

inductive D (Γ : List Formula) : Formula → Prop where
  | closed {p} : Proof p → D Γ p
  | hyp {p} : p ∈ Γ → D Γ p
  | mp {p q} : D Γ (.imp p q) → D Γ p → D Γ q

variable {Γ Δ : List Formula} {p q : Formula} {x y : Nat} {a b : Expr}

theorem D.nil (h : D [] p) : Proof p := by
  induction h with
  | closed h => exact h
  | hyp h => cases h
  | mp _ _ ih ik => exact .mp ih ik

theorem D.weaken (f : ∀ r, r ∈ Γ → r ∈ Δ) (h : D Γ p) : D Δ p := by
  induction h with
  | closed h => exact .closed h
  | hyp h => exact .hyp (f _ h)
  | mp _ _ ih ik => exact .mp ih ik

theorem D.wk (h : D Γ p) : D (q :: Γ) p := h.weaken (fun _ hr => List.Mem.tail _ hr)

theorem D.top : D (p :: Γ) p := .hyp (List.Mem.head _)

theorem D.lift (h : D Γ p) : D Γ (.imp q p) := .mp (.closed (.k _ _)) h

theorem D.identity (p : Formula) : D Γ (.imp p p) :=
  .mp (.mp (.closed (.s p (.imp p p) p)) (.closed (.k p (.imp p p)))) (.closed (.k p p))

theorem D.discharge (h : D (p :: Γ) q) : D Γ (.imp p q) := by
  induction h with
  | closed h => exact D.lift (.closed h)
  | hyp h =>
    cases h with
    | head => exact .identity _
    | tail _ h => exact D.lift (.hyp h)
  | mp _ _ ih ik => exact .mp (.mp (.closed (.s _ _ _)) ih) ik

theorem D.gen (hΓ : ∀ q ∈ Γ, q.omitVar x) (h : D Γ p) : D Γ (.all x p) := by
  induction h with
  | closed h => exact .closed (.gen _ h)
  | hyp h => exact .mp (.closed (.vac (hΓ _ h))) (.hyp h)
  | mp _ _ ih ik => exact .mp (.mp (.closed (.dist _ _ _)) ih) ik

theorem D.dne (h : D Γ (neg (neg p))) : D Γ p := .mp (.closed (.dne _)) h

theorem D.byContra (h : D (neg p :: Γ) .bot) : D Γ p := .dne (.discharge h)

theorem D.elim (h : D Γ .bot) : D Γ p := .byContra h.wk

def tw : Expr → Nat
  | .zero => 0
  | .var i => i+1
  | .succ a => tw a
  | .add a b | .mul a b => max (tw a) (tw b)

def fw : Formula → Nat
  | .bot => 0
  | .eq a b => max (tw a) (tw b)
  | .imp p q => max (fw p) (fw q)
  | .all x p => max (x+1) (fw p)

def lw : List Formula → Nat
  | [] => 0
  | p::Γ => max (fw p) (lw Γ)

theorem t_omit (h : tw a ≤ x) : a.omitVar x := by
  induction a with
  | zero => trivial
  | var i => rw [tw] at h; exact (by omega : i ≠ x)
  | succ _ ih => exact ih h
  | add a b ih ik | mul a b ih ik => rw [tw] at h; exact ⟨ih (by omega),ik (by omega)⟩

theorem f_omit (h : fw p ≤ x) : p.omitVar x := by
  induction p with
  | bot => trivial
  | eq _ _ => rw [fw] at h; exact ⟨t_omit (by omega),t_omit (by omega)⟩
  | imp _ _ ih ik => rw [fw] at h; exact ⟨ih (by omega),ik (by omega)⟩
  | all _ _ ih => rw [fw] at h; exact .inr (ih (by omega))

theorem l_omit (h : lw Γ ≤ x) : ∀ q ∈ Γ, q.omitVar x := by
  induction Γ with
  | nil => intro _ hm; cases hm
  | cons q Γ ih =>
    rw [lw] at h; intro r hr
    cases hr with
    | head => exact f_omit (by omega)
    | tail _ hm => exact ih (by omega) _ hm

theorem t_fix (h : a.omitVar x) : Expr.sub x b a = a := by
  induction a with
  | zero => rfl
  | var i => rw [Expr.sub,ite_eq_right (show i ≠ x from h)]
  | succ _ ih => rw [Expr.sub,ih h]
  | add _ _ ih ik | mul _ _ ih ik => rw [Expr.sub,ih h.1,ik h.2]

theorem sub_var_self (x : Nat) (a : Expr) : Expr.sub x (.var x) a = a := by
  induction a with
  | zero => rfl
  | var i => by_cases e : i = x <;> simp [Expr.sub,e]
  | succ _ ih => rw [Expr.sub,ih]
  | add _ _ ih ik | mul _ _ ih ik => rw [Expr.sub,ih,ik]

theorem inst_self (x : Nat) (p : Formula) : p.inst x (.var x) = p := by
  induction p with
  | bot => rfl
  | eq a b => rw [Formula.inst,sub_var_self,sub_var_self]
  | imp _ _ ih ik => rw [Formula.inst,ih,ik]
  | all y _ ih => by_cases e : y = x <;> simp [Formula.inst,e,ih]

theorem safe_self (x : Nat) (p : Formula) : p.safe x (.var x) := by
  induction p with
  | bot | eq => trivial
  | imp _ _ ih ik => exact ⟨ih,ik⟩
  | all y _ ih =>
    by_cases e : y = x
    · exact .inl e
    exact .inr ⟨Ne.symm e,ih⟩

theorem safe_new (h : fw p ≤ y) (x : Nat) : p.safe x (.var y) := by
  induction p with
  | bot | eq => trivial
  | imp _ _ ih ik => rw [fw] at h; exact ⟨ih (by omega),ik (by omega)⟩
  | all z _ ih =>
    rw [fw] at h
    exact .inr ⟨show y ≠ z by omega,ih (by omega)⟩

theorem sub_omit (a : Expr) (h : y ≠ x) : (Expr.sub x (.var y) a).omitVar x := by
  induction a with
  | zero => trivial
  | var i =>
    by_cases e : i = x
    · rw [Expr.sub,ite_eq_left e]; exact h
    rw [Expr.sub,ite_eq_right e]; exact e
  | succ _ ih => exact ih
  | add _ _ ih ik | mul _ _ ih ik => exact ⟨ih,ik⟩

theorem inst_omit (p : Formula) (h : y ≠ x) : (p.inst x (.var y)).omitVar x := by
  induction p with
  | bot => trivial
  | eq _ _ => exact ⟨sub_omit _ h,sub_omit _ h⟩
  | imp _ _ ih ik => exact ⟨ih,ik⟩
  | all z p ih =>
    by_cases e : z = x
    · rw [Formula.inst,ite_eq_left e]; exact .inl e
    rw [Formula.inst,ite_eq_right e]; exact .inr ih

theorem D.open_same (h : D Γ (.all x p)) : D Γ p := by
  have k := D.mp (.closed (.spec (safe_self x p))) h
  rwa [inst_self] at k

/-- Undo a fresh opening even for formulas with shadowing binders.
    The only inverse specialization at x is in an atomic equality. -/
theorem undo (hy : fw p ≤ y) (hne : y ≠ x) :
    Proof (.imp (.all y (p.inst x (.var y))) (.all x p)) := by
  let H := Formula.all y (p.inst x (.var y))
  have op : D [H] (p.inst x (.var y)) := D.open_same D.top
  have mv : D [H] (.imp (.eq (.var y) (.var x)) (.imp (p.inst x (.var y)) p)) := by
    have hr : D [H] (.imp (.eq (.var y) (.var x))
        (.imp (p.inst x (.var y)) (p.inst x (.var x)))) :=
      .closed (.replace (safe_new hy x) (safe_self _ _))
    rwa [inst_self] at hr
  have n : D [neg p,H] (neg (.eq (.var y) (.var x))) :=
    .discharge (.mp D.top.wk (.mp (.mp mv.wk.wk D.top) op.wk.wk))
  have g : D [neg p,H] (.all y (neg (.eq (.var y) (.var x)))) := by
    refine D.gen ?_ n
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨f_omit hy,trivial⟩
    rw [List.mem_singleton] at hq; subst q; exact .inl rfl
  have k : D [neg p,H] ((neg (.eq (.var y) (.var x))).inst y (.var x)) :=
    .mp (.closed (.spec (P := neg (.eq (.var y) (.var x))) (x := y) (t := .var x)
      ⟨trivial,trivial⟩)) g
  simp only [neg,Formula.inst,Expr.sub,ite_true,ite_eq_right hne.symm] at k
  have b : D [H] p := .byContra (.mp k (.closed (.refl _)))
  refine D.nil (.discharge (D.gen ?_ b))
  intro q hq; rw [List.mem_singleton] at hq; subst q
  exact .inr (inst_omit p hne)

#print axioms D.discharge
#print axioms undo
end ConjectureMachines.Zf173.Logic.PAInterp.Hilb
