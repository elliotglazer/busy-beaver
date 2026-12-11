import CoreInf
import Named
import EncodeNF145

namespace Quine.NF
open Classical
variable {V : Type} [Nonempty V] (N : NF V)

theorem infinite : N.cut.Infinity := by
  letI : Fact (∀ x, N.cut.isSet x) := ⟨fun _ => trivial⟩
  exact N.cut.nf_infinity

noncomputable def shiftFn (x : V) : V :=
  if N.mem x N.cut.nat then N.cut.succ x else x

theorem shiftInj {x y : V} (e : N.shiftFn x = N.shiftFn y) : x=y := by
  letI : Fact N.cut.Infinity := ⟨N.infinite⟩
  unfold shiftFn at e
  split at e <;> split at e
  · next a b => exact N.cut.succ_inj a b e
  · next a b => exact (b (e ▸ N.cut.succ_mem_nat a)).elim
  · next a b => exact (a (e.symm ▸ N.cut.succ_mem_nat b)).elim
  · exact e

theorem shiftMiss (x : V) : N.shiftFn x ≠ N.cut.zero := by
  unfold shiftFn
  split
  · exact (N.cut.zero_ne_succ _).symm
  · next a => exact fun h => a (h.symm ▸ N.cut.zero_mem_nat)

theorem shiftD {γ : Types} {i : Nat} (x y : T V γ (i+6)) :
    D N.mem γ (fun e => N.shiftFn (x e) = y e) :=
  let h := D.mem (M:=N.mem) x (par N.cut.nat)
  ((h.and (N.succD x y)).or (h.neg.and (D.eq x y))).congr fun e => by
    by_cases p : N.mem (x e) N.cut.nat <;> simp [shiftFn,par,p]

noncomputable def shift : Shift N where
  z := N.cut.zero
  s := N.shiftFn
  inj := N.shiftInj
  miss := N.shiftMiss
  sd := N.shiftD

end Quine.NF

namespace Quine.Pure
open NFUCut
variable {V : Type}

/-- Pure NF has only equality and membership as atomic formulas. -/
def noTag : Fml → Prop
  | .mem _ _ | .eq _ _ => True
  | .set _ => False
  | .neg p | .all _ p => noTag p
  | .and p q => noTag p ∧ noTag q

def erase : Fml → Fml
  | .set x => .eq x x
  | .mem x y => .mem x y
  | .eq x y => .eq x y
  | .neg p => .neg (erase p)
  | .all x p => .all x (erase p)
  | .and p q => .and (erase p) (erase q)

theorem pureErase (p : Fml) : noTag (erase p) := by
  induction p <;> simp_all [erase,noTag]
theorem typeErase (p : Fml) (σ : Types) : (erase p).strat σ = p.strat σ := by
  induction p <;> simp_all [erase,Fml.strat]
theorem satErase (m : V → V → Prop) (p : Fml) (e : Env V) :
    Sat m (fun _ => False) (erase p) e ↔ Sat m (fun _ => True) p e := by
  induction p generalizing e <;> simp_all [erase,Sat]

def Extensional (m : V → V → Prop) :=
  ∀ x y, (∀ z, m z x ↔ m z y) → x=y
def Comprehension (m : V → V → Prop) :=
  ∀ (σ : Nat → Nat) (p : Fml) (x : Nat), noTag p → p.strat σ = true →
    ∀ e : Nat → V, ∃ s, ∀ a, m a s ↔ Sat m (fun _ => False) p (Function.update e x a)

def cut (m : V → V → Prop) (ext : Extensional m) (comp : Comprehension m) : Model V where
  mem := m
  isSet := fun _ => True
  isSet_of_mem := fun _ => trivial
  ext := fun _ _ => ext _ _
  comp := by
    intro σ φ k h ρ
    obtain ⟨s,t⟩ := comp σ (erase φ) k (pureErase _) ((typeErase φ σ).trans h) ρ
    exact ⟨s,trivial,fun a => (t a).trans (satErase m φ _)⟩

end Quine.Pure
