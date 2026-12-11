module

public import HTerm

/-!
# Completeness for the arithmetic calculus

First prove truth at the canonical assignment of names, then use theorem
generalization and finite support to recover all assignments. This verifies
the full induction field with arbitrary parameters in the term model.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Hilb

variable {A : Arith} {Γ : List Formula} {p : Formula} {ρ σ : Nat → A.U}

def depth : Formula → Nat
  | .bot | .eq _ _ => 0
  | .imp p q => depth p + depth q + 1
  | .all _ p => depth p + 1

theorem depth_inst (p : Formula) (x : Nat) (a : Expr) : depth (p.inst x a) = depth p := by
  induction p with
  | bot | eq => rfl
  | imp _ _ ih ik => rw [Formula.inst,depth,depth,ih,ik]
  | all y _ ih =>
    by_cases h : y = x
    · rw [Formula.inst,ite_eq_left h]
    rw [Formula.inst,ite_eq_right h,depth,depth,ih]

theorem truth (hc : Cons Γ) (p : Formula) : T Γ p ↔ p.sat (model Γ) (label Γ) := by
  match p with
  | .bot => exact ⟨T.false_of_bot hc,fun h => False.elim h⟩
  | .eq a b =>
    rw [Formula.sat,eval_cls,eval_cls]; exact cls_eq.symm
  | .imp p q =>
    rw [T.imp_iff,Formula.sat]
    exact imp_congr (truth hc p) (truth hc q)
  | .all x p =>
    rw [Formula.sat]
    constructor
    · intro h a
      obtain ⟨y,hy,e⟩ := large_label hc a (fw p)
      have hs := safe_new hy x
      have hi := (truth hc (p.inst x (.var y))).mp ((T.proved (.spec hs)).mp h)
      rw [Formula.sat_inst _ hs,Expr.eval,e] at hi
      exact hi
    intro h; apply Classical.byContradiction; intro bad
    obtain ⟨y,hy,k⟩ := T.counter bad (fw p)
    apply (T.neg_iff hc).mp k
    apply (truth hc (p.inst x (.var y))).mpr
    rw [Formula.sat_inst _ (safe_new hy x)]
    exact h _
termination_by depth p
decreasing_by all_goals simp only [depth,depth_inst]; omega

theorem agree_t (a : Expr) (h : ∀ i < tw a, ρ i = σ i) : a.eval A ρ = a.eval A σ := by
  induction a with
  | zero => rfl
  | var x => exact h _ (Nat.lt_succ_self x)
  | succ _ ih => rw [Expr.eval,Expr.eval,ih h]
  | add _ _ ih ik | mul _ _ ih ik =>
    rw [tw] at h
    rw [Expr.eval,Expr.eval,ih (fun i hi => h i (by omega)),ik (fun i hi => h i (by omega))]

theorem agree_f (p : Formula) (h : ∀ i < fw p, ρ i = σ i) : p.sat A ρ ↔ p.sat A σ := by
  induction p generalizing ρ σ with
  | bot => exact Iff.rfl
  | eq a b =>
    rw [fw] at h
    rw [Formula.sat,Formula.sat,agree_t (σ := σ) a (fun i hi => h i (by omega)),
      agree_t (σ := σ) b (fun i hi => h i (by omega))]
  | imp _ _ ih ik =>
    rw [fw] at h
    exact imp_congr (ih (fun i hi => h i (by omega))) (ik (fun i hi => h i (by omega)))
  | all x p ih =>
    rw [fw] at h
    rw [Formula.sat,Formula.sat]; refine forall_congr' (fun d => ih (fun i hi => ?_))
    by_cases e : i = x
    · subst i; simp
    rw [upd_ne e,upd_ne e]; exact h i (by omega)

theorem finite_truth (hc : Cons Γ) (n : Nat) (ρ : Nat → Obj Γ)
    (hρ : ∀ i ≥ n, ρ i = label Γ i) (p : Formula) (d : Proof p) : p.sat (model Γ) ρ := by
  induction n generalizing ρ p with
  | zero =>
    have e : ρ = label Γ := funext (fun i => hρ i (Nat.zero_le i))
    rw [e]; exact (truth hc _).mp (T.proved d)
  | succ n ih =>
    let σ := upd ρ n (label Γ n)
    have hs : ∀ i ≥ n, σ i = label Γ i := by
      intro i hi; by_cases h : i = n
      · subst i; exact upd_self _ _ _
      exact (upd_ne h).trans (hρ _ (by omega))
    have h := ih σ hs (.all n p) (.gen _ d)
    rw [Formula.sat] at h
    have he : upd σ n (ρ n) = ρ := by
      unfold σ; rw [upd_twice]; funext i; by_cases e : i = n <;> simp [upd,e]
    exact he ▸ h (ρ n)

theorem valid (hc : Cons Γ) (ρ : Nat → Obj Γ) (d : Proof p) : p.sat (model Γ) ρ := by
  let σ (i : Nat) := if i < fw p then ρ i else label Γ i
  have hs : ∀ i ≥ fw p, σ i = label Γ i := fun i hi => ite_eq_right (Nat.not_lt_of_ge hi)
  exact (agree_f (A := model Γ) p (ρ := σ) (σ := ρ) (fun i hi => ite_eq_left hi)).mp
    (finite_truth hc _ σ hs p d)

theorem peano (hc : Cons Γ) : Peano (model Γ) where
  nz := by
    intro x
    refine Quotient.inductionOn x (fun t h => ?_)
    exact ((T.proved (.nz t)).mp (cls_eq.mp h)).false_of_bot hc
  inj := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b h => ?_)
    exact cls_eq.mpr ((T.proved (.inj a b)).mp (cls_eq.mp h))
  add0 := by
    intro x; exact Quotient.inductionOn x (fun t => cls_eq.mpr (T.proved (.add0 t)))
  addS := by
    intro x y; exact Quotient.inductionOn₂ x y (fun a b => cls_eq.mpr (T.proved (.addS a b)))
  mul0 := by
    intro x; exact Quotient.inductionOn x (fun t => cls_eq.mpr (T.proved (.mul0 t)))
  mulS := by
    intro x y; exact Quotient.inductionOn₂ x y (fun a b => cls_eq.mpr (T.proved (.mulS a b)))
  induct := by
    intro p x ρ base step
    have h := valid hc ρ (.ind x p)
    rw [Formula.sat,Formula.sat,Formula.sat,Formula.sat] at h
    apply h
    · exact (Formula.sat_inst _ (p.zero_safe x)).mpr base
    intro a
    rw [Formula.sat,Formula.sat_inst _ (p.succ_safe x),Expr.eval,Expr.eval,upd_self,upd_twice]
    exact step a

theorem countermodel (hn : ¬ Proof p) :
    ∃ M : Arith, Peano M ∧ ∃ ρ, ¬p.sat M ρ := by
  have hc : Cons [neg p] := neg_cons (fun h => hn h.nil)
  refine ⟨model [neg p],peano hc,label [neg p],?_⟩
  intro h
  exact (T.neg_iff hc).mp (T.given (List.Mem.head _)) ((truth hc p).mpr h)

theorem complete (h : ∀ M : Arith, Peano M → ∀ ρ, p.sat M ρ) : Proof p := by
  apply Classical.byContradiction; intro hn
  obtain ⟨M,hM,ρ,f⟩ := countermodel hn
  exact f (h M hM ρ)

theorem model_iff_con : (∃ M : Arith, Peano M) ↔ ConPA := by
  constructor
  · rintro ⟨M,hM⟩ d; exact d.sound hM (fun _ => M.zero)
  intro hc
  obtain ⟨M,hM,_⟩ := countermodel hc
  exact ⟨M,hM⟩

#print axioms truth
#print axioms peano
#print axioms complete
#print axioms model_iff_con
end ConjectureMachines.Zf173.Logic.PAInterp.Hilb
