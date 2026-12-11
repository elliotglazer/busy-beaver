module

public import BitFrame
public import PAHilbert

/-!
# First-order definability in an arbitrary Peano structure

A family of formulas can use named parameters from a countable supply.
A realization may rename this supply into any sufficiently rich tail.
No countability or standardness assumption on the arithmetic structure is used.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

@[reducible] def V (A : Arith) := A.U
variable {A : Arith} {n : Nat}
instance : OfNat (V A) 0 := ⟨A.zero⟩
instance : OfNat (V A) 1 := ⟨A.succ A.zero⟩
instance : Add (V A) := ⟨A.add⟩
instance : Mul (V A) := ⟨A.mul⟩
def S (x : V A) : V A := A.succ x
class Laws (A : Arith) : Prop where
  pa : Peano A

structure Slots (A : Arith) (n : Nat) where
  get : Fin n → V A

def Slots.trim (e : Slots A (n+1)) : Slots A n := ⟨fun i => e.get ⟨i.val,by omega⟩⟩
def Slots.last (e : Slots A (n+1)) := e.get ⟨n,Nat.lt_succ_self _⟩
def take (A : Arith) (n : Nat) (ρ : Nat → V A) : Slots A n := ⟨fun i => ρ i.val⟩

theorem trim_take (ρ : Nat → V A) (a : V A) :
    (take A (n+1) (upd ρ n a)).trim = take A n ρ := by
  unfold Slots.trim take; congr 1; funext i; exact upd_ne (Nat.ne_of_lt i.isLt)

theorem last_take (ρ : Nat → V A) (a : V A) :
    (take A (n+1) (upd ρ n a)).last = a := upd_self _ _ _

def Rich (σ τ : Nat → V A) :=
  ∀ i b : Nat, ∃ j ≥ b, τ j = σ i

theorem rich_supply (σ : Nat → V A) : ∃ τ, Rich σ τ := by
  exact ⟨fun j => σ (cUnpair j).1, fun i b =>
    ⟨cPair i b,right_le_cPair i b,by simp only [cUnpair_cPair]⟩⟩

theorem common (σ τ : Nat → V A) :
    ∃ π, ∀ δ, Rich π δ → Rich σ δ ∧ Rich τ δ := by
  refine ⟨fun k => if (cUnpair k).1 = 0 then σ (cUnpair k).2 else τ (cUnpair k).2,?_⟩
  intro δ h; constructor
  · intro i b; simpa only [cUnpair_cPair,ite_true] using h (cPair 0 i) b
  intro i b; simpa only [cUnpair_cPair,ite_eq_right (by decide : (1 : Nat) ≠ 0)] using h (cPair 1 i) b

def DT (x : Slots A n → V A) :=
  ∃ σ : Nat → V A, ∀ τ, Rich σ τ → ∃ t : Expr,
    ∀ ρ : Nat → V A, (∀ j ≥ n, ρ j = τ j) → t.eval A ρ = x (take A n ρ)

def DF (p : Slots A n → Prop) :=
  ∃ σ : Nat → V A, ∀ τ, Rich σ τ → ∃ φ : Formula,
    ∀ ρ : Nat → V A, (∀ j ≥ n, ρ j = τ j) → (φ.sat A ρ ↔ p (take A n ρ))

private theorem arg2 {α : Type} (f : α → α → α) {a b c d : α} (h : a = c) (k : b = d) : f a b = f c d := by rw [h,k]

namespace DT
variable {x y : Slots A n → V A}

theorem const (a : V A) : DT (fun _ : Slots A n => a) := by
  refine ⟨fun _ => a,fun τ h => ?_⟩
  obtain ⟨j,hj,e⟩ := h 0 n
  exact ⟨.var j, fun ρ hρ => (hρ j hj).trans e⟩

theorem top : DT (fun e : Slots A (n+1) => e.last) :=
  ⟨fun _ => 0,fun _ _ => ⟨.var n,fun _ _ => rfl⟩⟩

theorem up (h : DT x) : DT (fun e : Slots A (n+1) => x e.trim) := by
  obtain ⟨σ,h⟩ := h
  refine ⟨σ,fun τ ht => ?_⟩
  -- The old name n is now a varying slot. Re-realize with an unused gap in the tail.
  let δ (j : Nat) := if j = n then τ (n+1) else τ j
  have hδ : Rich σ δ := by
    intro i b
    obtain ⟨j,hj,e⟩ := ht i (b+n+1)
    exact ⟨j,by omega,by unfold δ; rw [ite_eq_right (by omega : j ≠ n)]; exact e⟩
  obtain ⟨u,hu⟩ := h δ hδ
  refine ⟨Expr.sub n (.var (n+1)) u,fun ρ hρ => ?_⟩
  rw [Expr.eval_sub]
  have htail : ∀ j ≥ n, upd ρ n (ρ (n+1)) j = δ j := by
    intro j hj; by_cases e : j = n
    · subst j; rw [upd_self]; simp [δ,hρ (n+1) (by omega)]
    rw [upd_ne e]; unfold δ; rw [ite_eq_right e,hρ _ (by omega)]
  have e : take A n (upd ρ n (ρ (n+1))) = (take A (n+1) ρ).trim := by
    unfold take Slots.trim; congr 1; funext i; exact upd_ne (Nat.ne_of_lt i.isLt)
  exact (hu _ htail).trans (congrArg x e)

theorem succ (p : DT x) : DT (fun e => S (x e)) := by
  obtain ⟨σ,h⟩ := p; refine ⟨σ,fun τ ht => ?_⟩
  obtain ⟨t,hr⟩ := h τ ht
  exact ⟨.succ t,fun ρ hρ => congrArg A.succ (hr ρ hρ)⟩

theorem add (p : DT x) (q : DT y) : DT (fun e => x e + y e) := by
  obtain ⟨σ,h⟩ := p; obtain ⟨π,k⟩ := q; obtain ⟨δ,f⟩ := common σ π
  refine ⟨δ,fun τ ht => ?_⟩
  obtain ⟨t,hr⟩ := h τ (f τ ht).1; obtain ⟨u,hs⟩ := k τ (f τ ht).2
  exact ⟨.add t u,fun ρ hρ => arg2 A.add (hr ρ hρ) (hs ρ hρ)⟩

theorem mul (p : DT x) (q : DT y) : DT (fun e => x e * y e) := by
  obtain ⟨σ,h⟩ := p; obtain ⟨π,k⟩ := q; obtain ⟨δ,f⟩ := common σ π
  refine ⟨δ,fun τ ht => ?_⟩
  obtain ⟨t,hr⟩ := h τ (f τ ht).1; obtain ⟨u,hs⟩ := k τ (f τ ht).2
  exact ⟨.mul t u,fun ρ hρ => arg2 A.mul (hr ρ hρ) (hs ρ hρ)⟩

theorem eq (p : DT x) (q : DT y) : DF (fun e => x e = y e) := by
  obtain ⟨σ,h⟩ := p; obtain ⟨π,k⟩ := q; obtain ⟨δ,f⟩ := common σ π
  refine ⟨δ,fun τ ht => ?_⟩
  obtain ⟨t,hr⟩ := h τ (f τ ht).1; obtain ⟨u,hs⟩ := k τ (f τ ht).2
  exact ⟨.eq t u,fun ρ hρ => by rw [Formula.sat,hr ρ hρ,hs ρ hρ]⟩

end DT
namespace DF
variable {P Q : Slots A n → Prop}

theorem bot : DF (fun _ : Slots A n => False) :=
  ⟨fun _ => 0,fun _ _ => ⟨.bot,fun _ _ => Iff.rfl⟩⟩

theorem imp (p : DF P) (q : DF Q) : DF (fun e => P e → Q e) := by
  obtain ⟨σ,h⟩ := p; obtain ⟨π,k⟩ := q; obtain ⟨δ,f⟩ := common σ π
  refine ⟨δ,fun τ ht => ?_⟩
  obtain ⟨t,hr⟩ := h τ (f τ ht).1; obtain ⟨u,hs⟩ := k τ (f τ ht).2
  exact ⟨.imp t u,fun ρ hρ => imp_congr (hr ρ hρ) (hs ρ hρ)⟩

theorem neg (p : DF P) : DF (fun e => ¬P e) := p.imp bot

theorem congr (p : DF P) (h : ∀ e, P e ↔ Q e) : DF Q := by
  obtain ⟨σ,d⟩ := p; refine ⟨σ,fun τ ht => ?_⟩
  obtain ⟨φ,hφ⟩ := d τ ht
  exact ⟨φ,fun ρ hρ => (hφ ρ hρ).trans (h _)⟩

theorem and (p : DF P) (q : DF Q) : DF (fun e => P e ∧ Q e) := by
  refine (p.imp q.neg).neg.congr (fun e => ?_)
  exact ⟨fun h => ⟨Classical.byContradiction (fun f => h (fun x => (f x).elim)),
    Classical.byContradiction (fun f => h (fun _ => f))⟩,fun h g => g h.1 h.2⟩

theorem or (p : DF P) (q : DF Q) : DF (fun e => P e ∨ Q e) := by
  refine (p.neg.imp q).congr (fun e => ?_)
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr h,fun h g => h.resolve_left g⟩

theorem iff (p : DF P) (q : DF Q) : DF (fun e => P e ↔ Q e) :=
  ((p.imp q).and (q.imp p)).congr (fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

theorem all {R : Slots A n → V A → Prop}
    (p : DF (fun e : Slots A (n+1) => R e.trim e.last)) : DF (fun e => ∀ d, R e d) := by
  obtain ⟨σ,d⟩ := p; refine ⟨σ,fun τ ht => ?_⟩
  obtain ⟨φ,hφ⟩ := d τ ht
  refine ⟨.all n φ,fun ρ hρ => ?_⟩
  rw [Formula.sat]
  refine forall_congr' (fun a => ?_)
  have h : ∀ j ≥ n+1, upd ρ n a j = τ j :=
    fun i hi => (upd_ne (by omega)).trans (hρ _ (by omega))
  have q := hφ _ h
  simpa only [trim_take,last_take] using q

theorem ex {R : Slots A n → V A → Prop}
    (p : DF (fun e : Slots A (n+1) => R e.trim e.last)) : DF (fun e => ∃ d, R e d) := by
  refine (all (R := fun e d => ¬ R e d) p.neg).neg.congr (fun e => ?_)
  exact ⟨fun h => Classical.byContradiction (fun f => h (fun a ha => f ⟨a,ha⟩)),
    fun ⟨a,ha⟩ f => f a ha⟩

end DF

def Def1 (P : V A → Prop) :=
  ∀ {n : Nat} {x : Slots A n → V A}, DT x → DF (fun e => P (x e))

def Def2 (P : V A → V A → Prop) :=
  ∀ {n : Nat} {x y : Slots A n → V A}, DT x → DT y → DF (fun e => P (x e) (y e))

theorem ind [m : Laws A] {P : V A → Prop}
    (h : DF (fun e : Slots A 1 => P e.last)) (base : P 0)
    (step : ∀ x, P x → P (S x)) : ∀ x, P x := by
  obtain ⟨σ,f⟩ := h
  obtain ⟨τ,hτ⟩ := rich_supply σ
  obtain ⟨φ,hφ⟩ := f τ hτ
  have e (x : V A) : φ.sat A (upd τ 0 x) ↔ P x := by
    have k := hφ (upd τ 0 x) (fun i hi => upd_ne (by omega))
    simpa only [last_take] using k
  exact fun x => (e x).mp (m.pa.induct φ 0 τ ((e 0).mpr base)
    (fun y hy => (e _).mpr (step y ((e y).mp hy))) x)

#print axioms DT.up
#print axioms ind
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
