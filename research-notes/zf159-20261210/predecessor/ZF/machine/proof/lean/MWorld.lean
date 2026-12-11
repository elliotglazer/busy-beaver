import MBasic
import Mathlib.Order.Zorn
noncomputable section
namespace Mid
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open NightPA
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "I" => cIA A
local notation "Q" => cQA A
local notation "E" => cEA A
local notation "L" => cMA A
variable {P : PAM M → Prop} (r : Rules P)
set_option maxHeartbeats 1500000

/-- Local deductions take internal theorem certificates as axioms.
Only an external finite number of local MP steps is used here. -/
inductive Ded (P : A → Prop) (g : Set A) : A → Prop where
  | ax {p} : P p → Ded P g p
  | loc {p} : p ∈ g → Ded P g p
  | mp {p q} : Ded P g (I p q) → Ded P g p → Ded P g q

variable {g j : Set (PAM M)} {p q : PAM M}

theorem Ded.mono (h : Ded P g p) (inc : g ⊆ j) : Ded P j p := by
  induction h with
  | ax h => exact .ax h
  | loc h => exact .loc (inc h)
  | mp _ _ h k => exact .mp h k

include r in
theorem deduct (d : Ded P (insert p g) q) : Ded P g (I p q) := by
  induction d with
  | @ax a h => exact .ax (r.mp (s_cK r a p) h)
  | @loc a h =>
    rcases h with e|h
    · subst a; exact .ax (s_cId r p)
    · exact .mp (.ax (s_cK r a p)) (.loc h)
  | @mp a b _ _ h k => exact .mp (.mp (.ax (s_cS r p a b)) h) k

def Cons (P : A → Prop) (g : Set A) := ¬Ded P g (botCode 0)

theorem compact {C : Set (Set A)} (hc : IsChain (· ⊆ ·) C) (ne : C.Nonempty)
    (h : Ded P (⋃₀ C) p) : ∃ g ∈ C, Ded P g p := by
  induction h with
  | ax h =>
    obtain ⟨g,hg⟩ := ne
    exact ⟨g,hg,.ax h⟩
  | loc h =>
    obtain ⟨g,hg,hx⟩ := Set.mem_sUnion.mp h
    exact ⟨g,hg,.loc hx⟩
  | mp _ _ ih ik =>
    obtain ⟨u,hu,f⟩ := ih
    obtain ⟨v,hv,x⟩ := ik
    by_cases h : u = v
    · subst v; exact ⟨u,hu,.mp f x⟩
    rcases hc hu hv h with a|b
    · exact ⟨v,hv,.mp (f.mono a) x⟩
    · exact ⟨u,hu,.mp f (x.mono b)⟩

structure World (P : A → Prop) where
  has : A → Prop
  th : ∀ {p}, P p → has p
  mp : ∀ {p q}, has (I p q) → has p → has q
  con : ¬has (botCode 0)
  full : ∀ p, ¬has p → has (negCode 0 p)

include r
theorem extend (c : Cons P g) : ∃ w : World P, ∀ q ∈ g, w.has q := by
  obtain ⟨s,inc,cs,ms⟩ := zorn_subset_nonempty {j | Cons P j}
    (fun C h hc ne => ⟨⋃₀ C, by
      intro e
      obtain ⟨j,hj,d⟩ := compact hc ne e
      exact h hj d,fun j hj => Set.subset_sUnion_of_mem hj⟩) g c
  refine ⟨⟨Ded P s,fun h => .ax h,fun f x => .mp f x,cs,?_⟩,fun _ h => .loc (inc h)⟩
  intro x hx
  apply Classical.byContradiction
  intro bad
  have ci : Cons P (insert x s) := fun d => bad (deduct r d)
  have sub : insert x s ⊆ s := ms ci (Set.subset_insert x s)
  exact hx (.loc (sub (Set.mem_insert x s)))

theorem imp (w : World P) (a b : A) : w.has (I a b) ↔ (w.has a → w.has b) := by
  refine ⟨fun h => w.mp h,?_⟩
  intro h
  by_cases u : w.has a
  · exact w.mp (w.th (s_cK r b a)) (h u)
  · exact w.mp (w.mp (w.th (s_cB r a (botCode 0) b)) (w.full a u)) (w.th (explode r 0 b))

theorem bot (w : World P) (i : A) : w.has (botCode i) ↔ False :=
  ⟨fun h => w.con (w.mp (w.th (explode r i (botCode 0))) h), False.elim⟩
theorem neg (w : World P) (i p : A) : w.has (negCode i p) ↔ ¬w.has p := by
  rw [negCode,imp r,bot r]

theorem falsify (h : ¬Ded P g p) : ∃ w : World P, (∀ q ∈ g, w.has q) ∧ ¬w.has p := by
  have c : Cons P (insert (negCode 0 p) g) :=
    fun b => h (.mp (.ax (dne r p)) (deduct r b))
  obtain ⟨w,k⟩ := extend r c
  exact ⟨w,fun _ h0 => k _ (.inr h0),(neg r _ 0 p).mp (k _ (.inl rfl))⟩

theorem valid (h : ∀ w : World P, w.has p) : P p := by
  apply Classical.byContradiction
  intro b
  have t : ¬Ded P ∅ p := by
    intro e
    apply b
    clear h b
    induction e with
    | ax a => exact a
    | loc a => exact False.elim a
    | mp _ _ a x => exact r.mp a x
  obtain ⟨w,_,k⟩ := falsify r t
  exact k (h w)

#print axioms valid
end Mid
