module

public import FactorOrder

/-!
# Divisibility codes for bounded first-order predicates

If b is a common multiple of all positive differences, multiplying a code by
1 + (j+1)b selects j and preserves membership at distinct indices. The elementary
cancellation proof avoids any assumption about primes or exponentiation.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

variable {A : Arith} {n : Nat}

def factor (b i : V A) := S (S i*b)
def Multiple (L b : V A) := b ≠ 0 ∧ ∀ i, i < L → Div (S i) b
def Prefix (L b : V A) (P : V A → Prop) (k w : V A) :=
  ∀ i, i < L → (Div (factor b i) w ↔ i < k ∧ P i)

theorem DT.factor {x y : Slots A n → V A} (hx : DT x) (hy : DT y) :
    DT (fun e => Factor.factor (x e) (y e)) := (hy.succ.mul hx).succ

theorem df_multiple : Def2 (Multiple (A := A)) := by
  intro k x y hx hy
  unfold Multiple
  apply DF.and (hy.eq (.const 0)).neg
  apply DF.all
  exact (DT.top.lt hx.up).imp (DT.top.succ.div hy.up)

theorem df_prefix (L b : V A) {P : V A → Prop} (hp : Def1 P) :
    Def2 (Prefix L b P) := by
  intro k x y hx hy
  unfold Prefix
  apply DF.all
  exact (DT.top.lt (.const L)).imp ((((DT.const b).factor .top).div hy.up).iff
    ((DT.top.lt hx.up).and (hp .top)))

variable [m : Laws A] {i j b w L : V A}
include m

theorem common_multiple (L : V A) : ∃ b, Multiple L b := by
  refine ind (P := fun k => ∃ b, Multiple k b) ?_ ?_ ?_ L
  · apply DF.ex; exact df_multiple DT.top.up .top
  · exact ⟨1,nz 0,fun i h => (lt_zero i h).elim⟩
  intro k h; obtain ⟨b,hb,hdiv⟩ := h
  refine ⟨b*S k,pos_mul hb (nz _),?_⟩
  intro i hi
  rcases lt_succ_iff.mp hi with hi|rfl
  · exact (hdiv i hi).mul _
  rw [times_comm]; exact Div.factor _ _

theorem factor_add (b i p : V A) :
    factor b (i+S p) = factor b i + S p*b := by
  unfold factor
  rw [← S_add i (S p),add_mul,S_add (S i*b)]

theorem difference_small (i p : V A) (h : i+S p < L) : p < L := by
  have h₁ : S p ≤ i + S p := by rw [plus_comm]; exact le_add _ _
  exact lt_of_le_of_lt (le_trans (lt_le (lt_succ p)) h₁) h

theorem Div.drop {x y : V A} (h : Div (S x) (x*y)) : Div (S x) y := by
  apply h.diff; rw [← S_mul]; exact Div.factor _ _

theorem div_difference (hi : i < L) (hj : j < L) (hne : i ≠ j)
    (h : Div (factor b i) (factor b j*w)) :
    ∃ p, p < L ∧ Div (factor b i) (S p*b*w) := by
  rcases tri i j with ⟨p,rfl⟩|e|⟨p,rfl⟩
  · refine ⟨p,difference_small i p hj,?_⟩
    rw [factor_add,add_mul] at h
    exact (Div.factor _ _).diff h
  · exact (hne e).elim
  refine ⟨p,difference_small j p hi,?_⟩
  apply h.diff
  rw [← add_mul,← factor_add]; exact Div.factor _ _

theorem preserves (hb : Multiple L b) (hi : i < L) (hj : j < L) (hne : i ≠ j) :
    Div (factor b i) (factor b j*w) ↔ Div (factor b i) w := by
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := div_difference hi hj hne h
    obtain ⟨k,hk⟩ := hb.2 p hp
    have e : (S p*b*w)*(k*S i*S i) = (S i*b)*((S i*b)*w) := by
      rw [hk]; ac_rfl
    have he := hd.mul (k*S i*S i)
    rw [e] at he
    exact Div.drop (Div.drop he)
  intro h; rw [times_comm]; exact h.mul _

theorem prefix_exists (hb : Multiple L b) {P : V A → Prop} (hp : Def1 P) (k : V A) :
    ∃ w, Prefix L b P k w := by
  refine ind (P := fun t => ∃ w, Prefix L b P t w) ?_ ?_ ?_ k
  · apply DF.ex; exact df_prefix L b hp DT.top.up .top
  · refine ⟨1,fun i _ => ⟨fun h => ?_,fun h => (lt_zero _ h.1).elim⟩⟩
    exact (Div.no_one (pos_mul (nz i) hb.1) h).elim
  intro t h; obtain ⟨w,hw⟩ := h
  by_cases add : t < L ∧ P t
  · refine ⟨factor b t*w,fun i hi => ?_⟩
    by_cases e : i = t
    · subst i; exact ⟨fun _ => ⟨lt_succ _,add.2⟩,fun _ => Div.factor _ _⟩
    rw [preserves hb hi add.1 e,hw i hi,lt_succ_iff]
    exact ⟨fun h => ⟨.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right e,h.2⟩⟩
  refine ⟨w,fun i hi => ?_⟩
  rw [hw i hi,lt_succ_iff]
  refine ⟨fun h => ⟨.inl h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  rcases h.1 with hit|e
  · exact hit
  subst i; exact (add ⟨hi,h.2⟩).elim

theorem bounded_code (L : V A) {P : V A → Prop} (hp : Def1 P) :
    ∃ b w, ∀ i, i < L → (Div (factor b i) w ↔ P i) := by
  obtain ⟨b,hb⟩ := common_multiple L
  obtain ⟨w,hw⟩ := prefix_exists hb hp L
  exact ⟨b,w,fun i hi => (hw i hi).trans ⟨fun h => h.2,fun h => ⟨hi,h⟩⟩⟩

#print axioms common_multiple
#print axioms preserves
#print axioms bounded_code
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
