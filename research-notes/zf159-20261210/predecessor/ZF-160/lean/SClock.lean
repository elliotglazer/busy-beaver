import SPre

namespace ChimeCmd.Spruce.Clock
open Cmd
variable {F : Schemes} {dd : Bool}

/-- At most four layers are consumed per positive command. The arity of AX
is controlled by inherited memory, so a fixed three-layer stride is unsound. -/
theorem fringe {x u : Nat} (hf : Force F dd x) (hc : Cheap F dd x u)
    {i j z : Nat} {r : Mem} (hj : j ≤ x)
    (hd : Done F dd (pad i x - j) r z) :
    z ≤ j ∨ 4*z+i ≤ 4*(j+u+4) := by
  induction i using Nat.strongRecOn generalizing j z r with
  | ind i ih =>
    by_cases hi : i < 4
    · have h := cheap_pad hc i (Nat.sub_le _ _) hd
      exact .inr (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, i=k+4 := ⟨i-4,by omega⟩
    change Done F dd (B (B (B (B (pad k x))))-j) r z at hd
    have hf' := force_pad hf k
    have hk := pad_lb k x
    cases j with
    | zero => exact False.elim ((force_B (force_B (force_B (force_B hf')))) r z hd)
    | succ j =>
      cases j with
      | zero =>
        obtain ⟨e,dm⟩ := near_mp (B (B (pad k x))) r
        rw [e] at hd
        obtain ⟨_,v,_,h⟩ := done_cons hd dm
        exact False.elim (force_B (force_B hf') _ v h)
      | succ j =>
        have hl := blt (pad k x)
        obtain ⟨e,da⟩ := near_ax (j:=j) (y:=B (pad k x)) r (by omega)
        rw [e] at hd
        split at da
        · obtain ⟨_,v,hz,h⟩ := done_cons hd da
          have ds := short (j:=j) (v:=pad k x) (by omega)
          have ht := cheap_step (cheap_self (F:=F) (dd:=dd) j) ds (Nat.le_refl _) h
          exact .inl (by omega)
        · obtain ⟨_,v,hz,h⟩ := done_cons hd da
          rcases ih (k+1) (by omega) (j:=j) (by omega) h with hh|hh
          · exact .inl (by omega)
          · exact .inr (by omega)

/-- Failure of any script below the barrier cannot advance a positive-command
clock beyond it. This proof also covers arbitrary choices of the optional field
consistent with the transition law on the successive memories. -/
theorem barrier (n : Nat) (pf : Proof F 1) (dd : Bool) :
    ∃ p, n ≤ p ∧ ∀ {l m z}, l ≤ p → Done F dd l m z → l+z ≤ p := by
  obtain ⟨t,hf⟩ := coded_force pf dd
  let k := 16+n
  let x := pad (k+1) t
  let u := t+(k+1)
  have hx : Force F dd x := force_pad hf _
  have hc : Cheap F dd x u := cheap_pad (cheap_self t) _
  have lo := pad_lb k t
  have huge : 6*u ≤ x :=
    Nat.le_trans (Nat.mul_le_mul_left 6 (show u ≤ pad k t+1 by unfold u;omega))
      (twice_tri 6 _ (by unfold k at *;omega))
  have hu : 16 ≤ u := by unfold u k;omega
  have hnx : n ≤ x := by unfold u k at huge;omega
  let i := 4*(u+4)
  let p := pad i x
  have hpx : x ≤ p := Nat.le_trans (Nat.le_add_right ..) (pad_lb i x)
  refine ⟨p,Nat.le_trans hnx hpx,?_⟩
  intro l m z hl hd
  by_cases h : p-l ≤ x
  · have he : pad i x - (p-l) = l := by change p-(p-l)=l;omega
    rw [← he] at hd
    rcases fringe hx hc h hd with hh|hh
    · omega
    · unfold i at hh;omega
  · have hh := cheap_pad hc i hl hd
    unfold i at hh;omega

#print axioms barrier
end ChimeCmd.Spruce.Clock
