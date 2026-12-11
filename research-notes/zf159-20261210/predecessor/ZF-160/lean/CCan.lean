import CWorld
import CAudit
namespace ChimeCmd.Canon
set_option maxHeartbeats 1500000
open Chime ChimeAudit

theorem a16 (w : World) (a d h : Nat)
    (hh : w.has (Q d (I (I (Q d h) a) a))) (na : ¬w.has (Q d a)) : w.has h :=
  w.mp (w.mp (w.th (Proof.a16 a d h)) hh) ((neg w d _).mpr na)

theorem symm1 (d h : Nat) (w : World) (bad : ¬w.has (Q d (N d (Q d h)))) : w.has h := by
  apply a16 w (N d (Q d h)) d h _ bad
  apply w.th
  apply Proof.gen
  apply valid
  intro z
  rw [imp,imp,neg]
  exact fun r h => r h h

theorem monotone (d : Nat) {x y : Nat} (e : Th (I x y)) (w : World)
    (hx : w.has (Q d x)) : w.has (Q d y) := by
  apply Classical.byContradiction
  intro n
  apply (neg w d (Q d x)).mp _ hx
  apply a16 w y d (N d (Q d x)) _ n
  apply w.th
  apply Proof.gen
  apply valid
  intro z
  rw [imp,imp]
  intro a
  by_cases k : z.has (Q d (N d (Q d x)))
  · exact a k
  · exact z.mp (z.th e) (symm1 d x z k)

theorem liftMP (d : Nat) {x y : Nat} (w : World)
    (f : w.has (Q d (I x y))) (hx : w.has (Q d x)) : w.has (Q d y) := by
  apply Classical.byContradiction
  intro n
  apply (neg w d (Q d x)).mp _ hx
  apply a16 w y d (N d (Q d x)) _ n
  apply monotone d _ w f
  apply valid
  intro z
  rw [imp,imp,imp,imp]
  intro r a
  by_cases k : z.has (Q d (N d (Q d x)))
  · exact a k
  · exact r (symm1 d x z k)

def rel (d : Nat) (w z : World) := ∀ p, w.has (Q d p) → z.has p

theorem relSymm {d : Nat} {w z : World} (r : rel d w z) : rel d z w := by
  intro p h
  apply symm1 d p w
  intro n
  exact (neg z d _).mp (r _ n) h

theorem box (d p : Nat) (w : World) : w.has (Q d p) ↔ ∀ v, rel d w v → v.has p := by
  refine ⟨fun h v r => r p h,?_⟩
  intro h
  let c : SetN := fun n => w.has (Q d n)
  have k : Ded c p := by
    apply Classical.byContradiction
    intro n
    obtain ⟨z,hz,b⟩ := falsify n
    exact b (h z hz)
  clear h
  induction k with
  | ax h => exact w.th (.gen d h)
  | localP h => exact h
  | mp _ _ f a => exact liftMP d w f a

def frame : Frame World where
  v i w := w.has i
  r := rel
  m i j w := i ≠ j ∧ ¬w.has (M i j)
  e i j w := i=j ∨ ¬w.has (E i j)

theorem canonical : Raw frame where
  dne _ := Classical.byContradiction
  sym := relSymm
  ax0 w := w.th .zero
  bot i w := bot w i
  imp i j w := imp w i j
  box := box
  mem := by
    intro i j h w
    exact ⟨fun m b => b.2 m,fun g => Classical.byContradiction (fun n => g ⟨h,n⟩)⟩
  diag i w h := h.1 rfl
  equ := by
    intro i j h w
    exact ⟨fun m b => b.elim h (fun n => n m),fun g => Classical.byContradiction (fun n => g (.inr n))⟩
  refl _ _ := .inl rfl
  g c y x cy cx w := w.th (.g c y x cy cx)

#print axioms symm1
#print axioms monotone
#print axioms liftMP
#print axioms box
#print axioms canonical
end ChimeCmd.Canon
