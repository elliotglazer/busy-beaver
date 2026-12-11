module

public import FactorAlgebra

/-! Order, divisibility and a polynomial pairing term in arbitrary models. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

variable {A : Arith} {n : Nat}
instance : LE (V A) := ⟨fun x y => ∃ a, y = x + a⟩
instance : LT (V A) := ⟨fun x y => ∃ a, y = x + S a⟩
def Div (d x : V A) := ∃ a, x = d*a
def pack (x y : V A) := (x+y)*(x+y)+x

variable {x y : Slots A n → V A}

theorem DT.le (hx : DT x) (hy : DT y) : DF (fun e => x e ≤ y e) := by
  change DF (fun e => ∃ a, y e = x e + a)
  apply DF.ex; exact hy.up.eq (hx.up.add .top)

theorem DT.lt (hx : DT x) (hy : DT y) : DF (fun e => x e < y e) := by
  change DF (fun e => ∃ a, y e = x e + S a)
  apply DF.ex; exact hy.up.eq (hx.up.add DT.top.succ)

theorem DT.div (hx : DT x) (hy : DT y) : DF (fun e => Div (x e) (y e)) := by
  unfold Div; apply DF.ex; exact hy.up.eq (hx.up.mul .top)

theorem DT.pack (hx : DT x) (hy : DT y) : DT (fun e => Factor.pack (x e) (y e)) :=
  ((hx.add hy).mul (hx.add hy)).add hx

section
variable [m : Laws A] {a b c d : V A}
include m

theorem le_self (a : V A) : a ≤ a := ⟨0,(add0 a).symm⟩

omit m in
theorem le_add (a b : V A) : a ≤ a+b := ⟨b,rfl⟩

theorem le_zero_bot (a : V A) : 0 ≤ a := ⟨a,(zero_add a).symm⟩

theorem le_trans (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,plus_assoc _ _ _⟩

theorem lt_of_le_of_lt (h : a ≤ b) (k : b < c) : a < c := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,by rw [plus_assoc,addS]⟩

theorem lt_of_lt_of_le (h : a < b) (k : b ≤ c) : a < c := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,by rw [plus_assoc,S_add]⟩

theorem lt_irr (a : V A) : ¬ a < a := by
  rintro ⟨u,h⟩; exact neq_sum a u h.symm

theorem lt_zero (a : V A) : ¬ a < 0 := by
  intro h; exact lt_irr _ (lt_of_le_of_lt (le_zero_bot a) h)

omit m in
theorem lt_le (h : a < b) : a ≤ b := by
  obtain ⟨u,e⟩ := h; exact ⟨S u,e⟩

theorem lt_succ (a : V A) : a < S a := ⟨0,(add1 _).symm⟩

theorem le_cases (h : a ≤ b) : a = b ∨ a < b := by
  obtain ⟨u,rfl⟩ := h
  rcases casesV u with rfl | ⟨v,rfl⟩
  · exact .inl (add0 _).symm
  exact .inr ⟨v,rfl⟩

theorem lt_iff_succ_le : a < b ↔ S a ≤ b := by
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨u,by rw [addS,S_add]⟩
  rintro ⟨u,rfl⟩; exact ⟨u,by rw [addS,S_add]⟩

theorem lt_succ_iff : a < S b ↔ a < b ∨ a = b := by
  constructor
  · rintro ⟨u,e⟩; rw [addS] at e
    exact (le_cases (a := a) (b := b) ⟨u,inj e⟩).symm
  rintro (h|rfl)
  · exact lt_of_lt_of_le h (lt_le (lt_succ _))
  exact lt_succ _

theorem comparable (a b : V A) : a ≤ b ∨ b ≤ a := by
  refine ind (P := fun u => a ≤ u ∨ u ≤ a) ?_ (.inr (le_zero_bot _)) ?_ b
  · exact ((DT.const a).le .top).or (DT.top.le (.const a))
  intro u h
  rcases h with h|h
  · exact .inl (le_trans h (lt_le (lt_succ _)))
  rcases le_cases h with rfl|h
  · exact .inl (lt_le (lt_succ _))
  exact .inr (lt_iff_succ_le.mp h)

theorem tri (a b : V A) : a < b ∨ a = b ∨ b < a := by
  rcases comparable a b with h|h
  · rcases le_cases h with e|e
    · exact .inr (.inl e)
    exact .inl e
  rcases le_cases h with e|e
  · exact .inr (.inl e.symm)
  exact .inr (.inr e)

theorem no_left (h : a+b = 0) : b = 0 := by
  rcases casesV b with h|⟨v,rfl⟩
  · exact h
  rw [addS] at h; exact (nz _ h).elim

theorem plus_le (d : V A) (h : a ≤ b) : d+a ≤ d+b := by
  obtain ⟨u,rfl⟩ := h; exact ⟨u,(plus_assoc _ _ _).symm⟩

theorem mul_le (d : V A) (h : a ≤ b) : d*a ≤ d*b := by
  obtain ⟨u,rfl⟩ := h; exact ⟨d*u,mul_add _ _ _⟩

theorem square_le (h : a ≤ b) : a*a ≤ b*b := by
  apply le_trans (mul_le a h)
  rw [times_comm a b]; exact mul_le b h

theorem pack_ge (a b : V A) : a ≤ pack a b := by
  unfold pack; rw [plus_comm _ a]; exact le_add _ _

theorem pack_lt (h : a+b < c+d) : pack a b < pack c d := by
  let p := a+b
  let q := c+d
  have e : p*p+p < S p*S p := by
    rw [mulS,S_mul]; exact ⟨p,rfl⟩
  have f : pack a b ≤ p*p+p := plus_le _ (le_add a b)
  have g : S p*S p ≤ pack c d :=
    le_trans (square_le (lt_iff_succ_le.mp h)) (le_add (q*q) c)
  exact lt_of_lt_of_le (lt_of_le_of_lt f e) g

theorem pack_inj (h : pack a b = pack c d) : a = c ∧ b = d := by
  rcases tri (a+b) (c+d) with e|e|e
  · have k := pack_lt e; rw [h] at k; exact (lt_irr _ k).elim
  · unfold pack at h
    rw [e] at h
    have f := cancelL h
    subst c; exact ⟨rfl,cancelL e⟩
  have k := pack_lt e; rw [h] at k; exact (lt_irr _ k).elim

theorem Div.mul (h : Div d a) (b : V A) : Div d (a*b) := by
  obtain ⟨u,rfl⟩ := h; exact ⟨u*b,times_assoc _ _ _⟩

omit m in
theorem Div.factor (a b : V A) : Div a (a*b) := ⟨b,rfl⟩

theorem Div.diff (h : Div d a) (k : Div d (a+b)) : Div d b := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,hv⟩ := k
  rcases comparable u v with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [mul_add] at hv; exact ⟨w,cancelL hv⟩
  rw [mul_add,plus_assoc] at hv
  have e := no_left (cancelL (hv.trans (add0 _).symm))
  exact ⟨0,e.trans (mul0 _).symm⟩

theorem Div.no_one {a : V A} (h : a ≠ 0) : ¬Div (S a) 1 := by
  rintro ⟨u,e⟩
  rcases casesV u with rfl|⟨v,rfl⟩
  · rw [mul0] at e; exact nz 0 e
  rw [mulS,addS] at e
  exact h (no_left (inj (x := 0) e).symm)

end
#print axioms comparable
#print axioms pack_inj
#print axioms Div.diff
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
