module
public import Positive
/-! Maximal extensions omitting a specified conclusion for the positive fragment. -/
@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Vault

structure FilterP where
  pred : Nat → Prop
  ax : ∀ {x}, CGB2Proof x → pred x
  mp : ∀ {x y}, pred (cI x y) → pred x → pred y

def FilterP.plus (P : FilterP) (x : Nat) : FilterP where
  pred y := P.pred (cI x y)
  ax h := P.mp (P.ax (gb2_cK _ _)) (P.ax h)
  mp h t := P.mp (P.mp (P.ax (gb2_cS _ _ _)) h) t

open Classical in
noncomputable def chain (P : FilterP) (z : Nat) : Nat → FilterP
  | 0 => P
  | i+1 =>
    let d := chain P z i
    if d.pred (cI i z) then d else d.plus i

theorem chain_up (P : FilterP) (z : Nat) {i k x : Nat} (le : i ≤ k)
    (h : (chain P z i).pred x) : (chain P z k).pred x := by
  induction le with
  | refl => exact h
  | @step j _ ih =>
    rw [chain]
    split
    · exact ih
    · exact (chain P z j).mp ((chain P z j).ax (gb2_cK x j)) ih

theorem chain_omit {P : FilterP} {z : Nat} (h : ¬P.pred z) (i : Nat) :
    ¬(chain P z i).pred z := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [chain]
    split
    · exact ih
    · assumption

noncomputable def large (P : FilterP) (z : Nat) : FilterP where
  pred x := ∃ i, (chain P z i).pred x
  ax h := ⟨0,P.ax h⟩
  mp := by
    rintro x y ⟨i,h⟩ ⟨j,g⟩
    exact ⟨max i j,(chain P z _).mp (chain_up _ _ (Nat.le_max_left _ _) h)
      (chain_up _ _ (Nat.le_max_right _ _) g)⟩

structure World where
  val : Nat → Prop
  ax : ∀ {x}, CGB2Proof x → val x
  arrow : ∀ {x y}, val (cI x y) ↔ (val x → val y)
  gap : ∃ x, ¬val x

theorem extend (P : FilterP) (z : Nat) (hz : ¬P.pred z) :
    ∃ w : World, (∀ {x}, P.pred x → w.val x) ∧ ¬ w.val z := by
  let d := large P z
  have hole : ¬ d.pred z := fun ⟨i,h⟩ => chain_omit hz i h
  have alt (x : Nat) : ¬ d.pred x → d.pred (cI x z) := by
    intro h
    by_cases hx : (chain P z x).pred (cI x z)
    · exact ⟨x,hx⟩
    · exfalso
      apply h
      refine ⟨x+1,?_⟩
      rw [chain]
      rw [ite_eq_right hx]
      exact (chain P z x).ax (gb2_cId x)
  have ex (y : Nat) : d.pred (cI z y) := by
    apply Classical.byContradiction
    intro no
    exact hole (d.mp (d.ax (gb2_cPeirce z y)) (alt _ no))
  have arr : ∀ {x y}, d.pred (cI x y) ↔ (d.pred x → d.pred y) := by
    intro x y
    refine ⟨d.mp,fun f => ?_⟩
    by_cases hx : d.pred x
    · exact d.mp (d.ax (gb2_cK _ _)) (f hx)
    · exact d.mp (d.mp (d.ax (gb2_cB _ _ _)) (alt _ hx)) (ex y)
  exact ⟨⟨d.pred,d.ax,arr,⟨z,hole⟩⟩,fun h => ⟨0,h⟩,hole⟩

theorem via {x : Nat} (h : ∀ w : World, w.val x) : CGB2Proof x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w,_,bad⟩ := extend ⟨CGB2Proof,id,CGB2Proof.mp⟩ x no
  exact bad (h w)

def either (x y : Nat) : Nat := cI (cI x y) y

theorem World.disj (w : World) (x y : Nat) : w.val (either x y) ↔ w.val x ∨ w.val y := by
  rw [either,w.arrow,w.arrow]
  exact ⟨fun h => Classical.byCases Or.inl (fun g => Or.inr (h fun v => (g v).elim)),
    fun s h => s.elim h id⟩

#print axioms via
end ConjectureMachines.Zf173.Logic.Vault
