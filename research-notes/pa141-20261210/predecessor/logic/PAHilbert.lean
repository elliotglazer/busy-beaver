module

public import PAInduction

/-!
# A conventional named-variable Hilbert presentation of Peano arithmetic

The source calculus is given syntactically, independently of arithmetic models.
Specialization and equality replacement check capture at every binder crossed.
Full induction allows all first-order formulas and arbitrary free parameters.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp

def Expr.omitVar (x : Nat) : Expr → Prop
  | .var y => y ≠ x
  | .zero => True
  | .succ a => a.omitVar x
  | .add a b | .mul a b => a.omitVar x ∧ b.omitVar x

def Expr.sub (x : Nat) (t : Expr) : Expr → Expr
  | .var y => if y = x then t else .var y
  | .zero => .zero
  | .succ a => .succ (Expr.sub x t a)
  | .add a b => .add (Expr.sub x t a) (Expr.sub x t b)
  | .mul a b => .mul (Expr.sub x t a) (Expr.sub x t b)

def Formula.omitVar (x : Nat) : Formula → Prop
  | .bot => True
  | .eq a b => a.omitVar x ∧ b.omitVar x
  | .imp φ ψ => φ.omitVar x ∧ ψ.omitVar x
  | .all y φ => y = x ∨ φ.omitVar x

def Formula.safe (x : Nat) (t : Expr) : Formula → Prop
  | .bot | .eq _ _ => True
  | .imp φ ψ => φ.safe x t ∧ ψ.safe x t
  | .all y φ => y = x ∨ (t.omitVar y ∧ φ.safe x t)

def Formula.inst (x : Nat) (t : Expr) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (Expr.sub x t a) (Expr.sub x t b)
  | .imp φ ψ => .imp (φ.inst x t) (ψ.inst x t)
  | .all y φ => if y = x then .all y φ else .all y (φ.inst x t)

section
variable {A : Arith} {x y : Nat} {a b t : Expr} {φ ψ : Formula}

theorem Expr.eval_omit (ρ : Nat → A.U) (d : A.U) (h : t.omitVar x) :
    t.eval A (upd ρ x d) = t.eval A ρ := by
  induction t with
  | zero => rfl
  | var => exact upd_ne h
  | succ _ ih => rw [eval,eval,ih h]
  | add _ _ ih ik | mul _ _ ih ik => rw [eval,eval,ih h.1,ik h.2]

theorem Expr.eval_sub (ρ : Nat → A.U) (a : Expr) :
    (Expr.sub x t a).eval A ρ = a.eval A (upd ρ x (t.eval A ρ)) := by
  induction a with
  | zero => rfl
  | var k => by_cases h : k = x <;> simp [sub,eval,upd,h]
  | succ a ih => rw [sub,eval,eval,ih]
  | add a b ih ik | mul a b ih ik => rw [sub,eval,eval,ih,ik]

theorem Formula.sat_omit (ρ : Nat → A.U) (d : A.U) (h : φ.omitVar x) :
    φ.sat A (upd ρ x d) ↔ φ.sat A ρ := by
  induction φ generalizing ρ with
  | bot => exact Iff.rfl
  | eq t u => rw [sat,sat,Expr.eval_omit ρ d h.1,Expr.eval_omit ρ d h.2]
  | imp P Q ih ik => exact imp_congr (ih ρ h.1) (ik ρ h.2)
  | all z P ih =>
    rw [sat,sat]; apply forall_congr'; intro e
    by_cases he : z = x
    · subst z; rw [upd_twice]
    rw [upd_comm ρ (Ne.symm he)]; exact ih _ (Or.resolve_left h he)

theorem Formula.sat_inst (ρ : Nat → A.U) (h : φ.safe x t) :
    (φ.inst x t).sat A ρ ↔ φ.sat A (upd ρ x (t.eval A ρ)) := by
  induction φ generalizing ρ with
  | bot => exact Iff.rfl
  | eq a b => rw [inst,sat,sat,Expr.eval_sub,Expr.eval_sub]
  | imp P Q ih ik => exact imp_congr (ih ρ h.1) (ik ρ h.2)
  | all z P ih =>
    by_cases he : z = x
    · subst z; simp only [inst,ite_true,sat,upd_twice]
    have ht := Or.resolve_left h he
    rw [inst,ite_eq_right he,sat,sat]
    refine forall_congr' (fun d => ?_)
    rw [ih _ ht.2,Expr.eval_omit ρ d ht.1,upd_comm ρ he]

theorem Formula.zero_safe (x : Nat) (φ : Formula) : φ.safe x .zero := by
  induction φ with
  | bot | eq => trivial
  | imp _ _ ih ik => exact ⟨ih,ik⟩
  | all _ _ ih => exact .inr ⟨trivial,ih⟩

theorem Formula.succ_safe (x : Nat) (φ : Formula) : φ.safe x (.succ (.var x)) := by
  induction φ with
  | bot | eq => trivial
  | imp _ _ ih ik => exact ⟨ih,ik⟩
  | all y _ ih =>
    by_cases he : y = x
    · exact .inl he
    exact .inr ⟨Ne.symm he,ih⟩

end

inductive Proof : Formula → Prop where
  | k (P Q) : Proof (.imp P (.imp Q P))
  | s (P Q R) : Proof (.imp (.imp P (.imp Q R)) (.imp (.imp P Q) (.imp P R)))
  | dne (P) : Proof (.imp (.imp (.imp P .bot) .bot) P)
  | dist (x P Q) : Proof (.imp (.all x (.imp P Q)) (.imp (.all x P) (.all x Q)))
  | vac {x P} : Formula.omitVar x P → Proof (.imp P (.all x P))
  | spec {x t P} : Formula.safe x t P → Proof (.imp (.all x P) (P.inst x t))
  | refl (t) : Proof (.eq t t)
  | replace {x a b P} : Formula.safe x a P → Formula.safe x b P →
      Proof (.imp (.eq a b) (.imp (P.inst x a) (P.inst x b)))
  | nz (a) : Proof (.imp (.eq (.succ a) .zero) .bot)
  | inj (a b) : Proof (.imp (.eq (.succ a) (.succ b)) (.eq a b))
  | add0 (a) : Proof (.eq (.add a .zero) a)
  | addS (a b) : Proof (.eq (.add a (.succ b)) (.succ (.add a b)))
  | mul0 (a) : Proof (.eq (.mul a .zero) .zero)
  | mulS (a b) : Proof (.eq (.mul a (.succ b)) (.add (.mul a b) a))
  | ind (x : Nat) (P : Formula) :
      Proof (.imp (P.inst x .zero) (.imp (.all x (.imp P (P.inst x (.succ (.var x))))) (.all x P)))
  | mp {P Q} : Proof (.imp P Q) → Proof P → Proof Q
  | gen (x : Nat) {P} : Proof P → Proof (.all x P)

variable {A : Arith} {φ : Formula}

theorem Proof.sound (hA : Peano A) (h : Proof φ) (ρ : Nat → A.U) : φ.sat A ρ := by
  induction h generalizing ρ with
  | k => exact fun p _ => p
  | s => exact fun k f p => k p (f p)
  | dne => exact fun h => Classical.byContradiction h
  | dist => exact fun f h d => f d (h d)
  | vac hf => exact fun h d => (Formula.sat_omit ρ d hf).mpr h
  | @spec x t P h => exact fun k => (Formula.sat_inst ρ h).mpr (k (t.eval A ρ))
  | refl => exact rfl
  | @replace x a b P h k =>
    intro e p
    have hp := (Formula.sat_inst ρ h).mp p
    change a.eval A ρ = b.eval A ρ at e
    rw [e] at hp
    exact (Formula.sat_inst ρ k).mpr hp
  | nz => exact hA.nz _
  | inj => exact hA.inj
  | add0 => exact hA.add0 _
  | addS => exact hA.addS _ _
  | mul0 => exact hA.mul0 _
  | mulS => exact hA.mulS _ _
  | ind x P =>
    intro h0 hs
    refine hA.induct P x ρ ((Formula.sat_inst ρ (P.zero_safe x)).mp h0) ?_
    intro d hd
    have h := (Formula.sat_inst (upd ρ x d) (P.succ_safe x)).mp (hs d hd)
    rw [Expr.eval,Expr.eval,upd_self,upd_twice] at h; exact h
  | mp _ _ ih ik => exact ih ρ (ik ρ)
  | gen _ _ ih => exact fun d => ih _

def ConPA := ¬ Proof .bot

theorem conPA_of_set_consistency (hc : ¬ND One.SetAx [] .bot) : ConPA := by
  obtain ⟨A,hA⟩ := arithmetic_of_set_consistency hc
  exact fun d => Proof.sound hA d (fun _ => A.zero)

/-- A classical implication between derivability predicates. This argument does
    not construct a primitive recursive map on codes of proofs. -/
theorem set_refutation_of_pa_refutation (h : Proof .bot) : ND One.SetAx [] .bot :=
  Classical.byContradiction (fun hc => conPA_of_set_consistency hc h)

#print axioms Proof.sound
#print axioms conPA_of_set_consistency
#print axioms set_refutation_of_pa_refutation
end ConjectureMachines.Zf173.Logic.PAInterp
