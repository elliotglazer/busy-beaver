-- Adapted for the joint 147-state calculus, December 2026.
module
public import Worlds
/-! Absolute modal laws and the canonical accessibility relation. -/
@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Vault
open CGB2Proof

theorem law (w : World) {a d h : Nat} (ha : ¬ w.val a)
    (j : w.val (cQ h (cQ a (either (cQ h a) d)))) :
    w.val (cQ h (cQ a (cQ h d))) ∧ w.val d := by
  have l := w.ax (axA16 d a h)
  rw [cAxA16,w.arrow,w.arrow,w.arrow,w.arrow] at l
  exact ⟨Classical.byContradiction fun bad => ha (l j (fun hx => (bad hx).elim)),
    Classical.byContradiction fun bad => ha (l j (fun _ hx => (bad hx).elim))⟩

theorem proj (w : World) {h x : Nat} (q : w.val (cQ h x)) : w.val x := by
  let d := cI (cQ h x) x
  have j : CGB2Proof (either (cQ h x) d) := gb2_cContr _ _
  exact Classical.byContradiction fun nx =>
    nx (w.arrow.mp (law w nx (w.ax (gen h (gen x j)))).2 q)

theorem rotate {h a d : Nat} (j : CGB2Proof (either (cQ h a) d)) :
    CGB2Proof (either (cQ h d) a) := by
  apply via; intro w; rw [w.disj]
  by_cases s : w.val a
  · exact Or.inr s
  exact Or.inl (proj w (proj w (law w s (w.ax (gen h (gen a j)))).1))

theorem symP (h x b : Nat) : CGB2Proof (either (cQ h (cI (cQ h x) b)) x) :=
  rotate (gb2_cContr _ _)

theorem mono (h : Nat) {x y : Nat} (p : CGB2Proof (cI x y)) :
    CGB2Proof (cI (cQ h x) (cQ h y)) := by
  let a := cI (cQ h x) (cQ h y)
  have j : CGB2Proof (either (cQ h a) y) := by
    apply via; intro w; rw [w.disj]
    exact ((w.disj _ _).mp (w.ax (symP h x (cQ h y)))).imp id (w.arrow.mp (w.ax p))
  apply via; intro w
  have r := (w.disj _ _).mp (w.ax (rotate j))
  rw [w.arrow]
  exact fun t => r.elim id (fun k => (w.arrow.mp k) t)

theorem kBox (h x y : Nat) : CGB2Proof (cI (cQ h x) (cI (cQ h (cI x y)) (cQ h y))) := by
  let a := cI (cQ h x) (cI (cQ h (cI x y)) (cQ h y))
  have j : CGB2Proof (either (cQ h a) y) := by
    apply via; intro w; rw [w.disj]
    rcases (w.disj _ _).mp (w.ax (symP h x (cI (cQ h (cI x y)) (cQ h y)))) with hq|hx
    · exact Or.inl hq
    rcases (w.disj _ _).mp (w.ax (symP h (cI x y) (cI (cQ h x) (cQ h y)))) with hq|hxy
    · exact Or.inl (w.arrow.mp (w.ax (mono h (gb2_cSwap _ _ _))) hq)
    exact Or.inr (w.arrow.mp hxy hx)
  apply via; intro w
  rcases (w.disj _ _).mp (w.ax (rotate j)) with hy|ha
  · exact w.arrow.mpr fun _ => w.arrow.mpr fun _ => hy
  exact ha

theorem four (w : World) {h x : Nat} (q : w.val (cQ h x)) : w.val (cQ h (cQ h x)) := by
  let a := cI (cQ h x) (cQ h (cQ h x))
  have j := symP h x (cQ h (cQ h x))
  apply Classical.byContradiction; intro no
  have ha : ¬ w.val a := fun f => no (w.arrow.mp f q)
  have p := (law w ha (w.ax (gen h (gen a j)))).1
  exact no (w.arrow.mp (w.ax (mono h (via fun v => v.arrow.mpr (proj v)))) p)

def Rel (i : Nat) (w v : World) : Prop := ∀ {x}, w.val (cQ i x) → v.val x

theorem World.box (w : World) (i x : Nat) :
    w.val (cQ i x) ↔ ∀ v, Rel i w v → v.val x := by
  refine ⟨fun h _ r => r h,fun f => ?_⟩
  apply Classical.byContradiction; intro no
  let d : FilterP := ⟨fun a => w.val (cQ i a),fun h => w.ax (gen i h),
    fun {a b} h g => w.arrow.mp (w.arrow.mp (w.ax (kBox i a b)) g) h⟩
  obtain ⟨v,r,bad⟩ := extend d x no
  exact bad (f v r)

theorem Rel.rev {w v : World} {i : Nat} (r : Rel i w v) : Rel i v w := by
  intro x h
  apply Classical.byContradiction; intro no
  obtain ⟨b,nb⟩ := v.gap
  have q := ((w.disj _ _).mp (w.ax (symP i x b))).resolve_right no
  exact nb (v.arrow.mp (r q) h)

theorem Rel.trans {u w v : World} {i : Nat} (r : Rel i u w) (s : Rel i w v) :
    Rel i u v := fun h => s (r (four u h))

theorem Rel.refl (i : Nat) (w : World) : Rel i w w := fun h => proj w h

theorem interchange (w : World) {a h d : Nat} (ha : ¬ w.val a)
    (hd : w.val (cQ h (cQ a d))) : w.val (cQ a (cQ h d)) := by
  have j : CGB2Proof (cI d (either (cQ h a) d)) := by
    apply via; intro v; rw [v.arrow,v.disj]; exact Or.inr
  exact proj w (law w ha (w.arrow.mp (w.ax (mono h (mono a j))) hd)).1

#print axioms interchange
end ConjectureMachines.Zf173.Logic.Vault
