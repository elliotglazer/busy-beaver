module

public import PANumbers

/-!
# First-order arithmetic syntax and definable term graphs

The language uses zero, successor, addition, multiplication and identity, with
falsum, implication and universal quantification. The others are abbreviations.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp

structure Arith where
  U : Type
  zero : U
  succ : U → U
  add : U → U → U
  mul : U → U → U

inductive Expr where
  | var (x : Nat)
  | zero
  | succ (t : Expr)
  | add (t u : Expr)
  | mul (t u : Expr)

inductive Formula where
  | bot
  | eq (t u : Expr)
  | imp (φ ψ : Formula)
  | all (x : Nat) (φ : Formula)

def Expr.eval (A : Arith) (ρ : Nat → A.U) : Expr → A.U
  | .var k => ρ k
  | .zero => A.zero
  | .succ t => A.succ (eval A ρ t)
  | .add t u => A.add (eval A ρ t) (eval A ρ u)
  | .mul t u => A.mul (eval A ρ t) (eval A ρ u)

def Formula.sat (A : Arith) (ρ : Nat → A.U) : Formula → Prop
  | .bot => False
  | .eq t u => t.eval A ρ = u.eval A ρ
  | .imp φ ψ => sat A ρ φ → sat A ρ ψ
  | .all x φ => ∀ d : A.U, sat A (upd ρ x d) φ

structure Peano (A : Arith) : Prop where
  nz : ∀ x, A.succ x ≠ A.zero
  inj : ∀ {x y}, A.succ x = A.succ y → x = y
  add0 : ∀ x, A.add x A.zero = x
  addS : ∀ x y, A.add x (A.succ y) = A.succ (A.add x y)
  mul0 : ∀ x, A.mul x A.zero = A.zero
  mulS : ∀ x y, A.mul x (A.succ y) = A.add (A.mul x y) x
  induct : ∀ (φ : Formula) (x : Nat) (ρ : Nat → A.U),
    φ.sat A (upd ρ x A.zero) →
    (∀ d : A.U, φ.sat A (upd ρ x d) → φ.sat A (upd ρ x (A.succ d))) →
    ∀ d : A.U, φ.sat A (upd ρ x d)

namespace Space
variable (M : Space)

noncomputable abbrev arith : Arith := ⟨M.Num,M.zero,M.succ,M.add,M.mul⟩

def Out (a : M.Num) (z : M.U) := M.Dom z ∧ M.val z = a

theorem out_rep (a : M.Num) : M.Out a (M.rep a) := ⟨M.rep_dom a,M.val_rep a⟩

theorem out_val (x z : M.U) :
    M.Out (M.val x) z ↔ M.Sim z x ∨ (¬ M.Dom x ∧ M.Zero z) := by
  constructor
  · intro h
    by_cases hx : M.Dom x
    · exact .inl ((M.val_eq h.1 hx).mp h.2)
    have h0 : M.val x = M.zero := dite_eq_right hx
    exact .inr ⟨hx,M.is_zero h.1 (h.2.trans h0)⟩
  · rintro (h | ⟨hx,h⟩)
    · exact ⟨h.dom.1,(M.val_eq h.dom.1 h.dom.2).mpr h⟩
    exact ⟨h.dom,(M.val_zero h).trans (show M.val x = M.zero from dite_eq_right hx).symm⟩

theorem out_zero (z : M.U) : M.Out M.zero z ↔ M.Zero z :=
  ⟨fun h => M.is_zero h.1 h.2,fun h => ⟨h.dom,M.val_zero h⟩⟩

theorem out_succ (a : M.Num) (z : M.U) :
    M.Out (M.succ a) z ↔ ∃ x, M.Out a x ∧ ∃ p, M.Next x p ∧ M.Sim p z := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := M.next_exists (M.rep a)
    have he := M.eval_succ (M.rep_dom a) hp
    rw [M.val_rep] at he
    exact ⟨_,M.out_rep a,p,hp,(M.val_eq ((M.rep_dom _).next hp) h.1).mp (he.symm.trans h.2.symm)⟩
  · rintro ⟨x,hx,p,hp,hs⟩
    refine ⟨hs.dom.2,?_⟩
    rw [← hx.2, M.eval_succ hx.1 hp]
    exact (M.val_eq hs.dom.2 hs.dom.1).mpr hs.symm

theorem out_bin (op : M.Num → M.Num → M.Num) (R : M.U → M.U → M.U → Prop)
    (total : ∀ {x y}, M.Dom x → M.Dom y → ∃ p, R x y p)
    (sound : ∀ {x y p}, M.Dom x → M.Dom y → R x y p →
      M.Dom p ∧ op (M.val x) (M.val y) = M.val p)
    (a b : M.Num) (z : M.U) :
    M.Out (op a b) z ↔ ∃ x y, M.Out a x ∧ M.Out b y ∧ ∃ p, R x y p ∧ M.Sim p z := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := total (M.rep_dom a) (M.rep_dom b)
    obtain ⟨hd,he⟩ := sound (M.rep_dom a) (M.rep_dom b) hp
    rw [M.val_rep,M.val_rep] at he
    exact ⟨_,_,M.out_rep a,M.out_rep b,p,hp,(M.val_eq hd h.1).mp (he.symm.trans h.2.symm)⟩
  · rintro ⟨x,y,hx,hy,p,hp,hs⟩
    refine ⟨hs.dom.2,?_⟩
    rw [← hx.2,← hy.2,(sound hx.1 hy.1 hp).2]
    exact (M.val_eq hs.dom.2 hs.dom.1).mpr hs.symm

theorem out_add (a b : M.Num) (z : M.U) :
    M.Out (M.add a b) z ↔ ∃ x y, M.Out a x ∧ M.Out b y ∧ ∃ p, M.Plus x y p ∧ M.Sim p z :=
  M.out_bin M.add M.Plus (fun hx hy => Plus.total hx hy)
    (fun hx _ h => ⟨h.dom.2,M.eval_add hx h⟩) a b z

theorem out_mul (a b : M.Num) (z : M.U) :
    M.Out (M.mul a b) z ↔ ∃ x y, M.Out a x ∧ M.Out b y ∧ ∃ p, M.Times x y p ∧ M.Sim p z :=
  M.out_bin M.mul M.Times (fun hx hy => Times.total hx hy)
    (fun hx _ h => ⟨h.dom.2,M.eval_mul hx h⟩) a b z

theorem out_eq (a b : M.Num) : a = b ↔ ∃ x, M.Out a x ∧ M.Out b x := by
  constructor
  · rintro rfl; exact ⟨_,M.out_rep _,M.out_rep _⟩
  rintro ⟨x,h,k⟩; exact h.2.symm.trans k.2

/-- Input names vary uniformly over the current environment. They need not be
    distinct, and the associated objects need not already belong to Dom. -/
theorem df_expr (t : Expr) {n : Nat} (ρ : Nat → Env M n → M.U)
    (hρ : ∀ i, Term (ρ i)) {z : Env M n → M.U} (hz : Term z) :
    DF (fun e => M.Out (t.eval M.arith (fun i => M.val (ρ i e))) (z e)) := by
  induction t generalizing n with
  | var i =>
    exact ((M.df_sim hz (hρ i)).or ((M.df_dom (hρ i)).neg.and (M.df_zero hz))).congr
      (fun e => (M.out_val _ _).symm)
  | zero => exact (M.df_zero hz).congr (fun _ => (M.out_zero _).symm)
  | succ t ih =>
    refine DF.congr ?_ (fun _ => (M.out_succ _ _).symm)
    apply DF.ex
    apply DF.and (ih (fun i e => ρ i e.trim) (fun i => (hρ i).up) .top)
    apply DF.ex
    exact (M.df_next Term.top.up .top).and (M.df_sim .top hz.up.up)
  | add t u ih ik =>
    refine DF.congr ?_ (fun _ => (M.out_add _ _ _).symm)
    apply DF.ex; apply DF.ex
    apply DF.and (ih (fun i e => ρ i e.trim.trim) (fun i => (hρ i).up.up) Term.top.up)
    apply DF.and (ik (fun i e => ρ i e.trim.trim) (fun i => (hρ i).up.up) .top)
    apply DF.ex
    exact (M.df_plus Term.top.up.up Term.top.up .top).and (M.df_sim .top hz.up.up.up)
  | mul t u ih ik =>
    refine DF.congr ?_ (fun _ => (M.out_mul _ _ _).symm)
    apply DF.ex; apply DF.ex
    apply DF.and (ih (fun i e => ρ i e.trim.trim) (fun i => (hρ i).up.up) Term.top.up)
    apply DF.and (ik (fun i e => ρ i e.trim.trim) (fun i => (hρ i).up.up) .top)
    apply DF.ex
    exact (M.df_times Term.top.up.up Term.top.up .top).and (M.df_sim .top hz.up.up.up)

#print axioms df_expr
end Space
end ConjectureMachines.Zf173.Logic.PAInterp
