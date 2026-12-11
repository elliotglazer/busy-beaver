import Seed

namespace Wall
open Unary

-- PC 2009 transfers O into S, then selects PC 2011.
def moving (o s : Nat) : Regs :=
  fun j => if j = 0 then o else if j = 6 then s else regs j

private theorem movedec (o s : Nat) : upd (moving o s) 0 false = moving (o-1) s := by
  funext j
  by_cases h : j = 0 <;> simp [upd, moving, h, after]

private theorem moveinc (o s : Nat) : upd (moving o s) 6 true = moving o (s+1) := by
  funext j
  by_cases h : j = 6
  · subst j
    rfl
  · simp [upd, moving, h]

private theorem back (a b : State) (live : a.1 ≠ program.halt)
    (slot : (program.node a.1).j.val < 7) (h : ShortPath (next program a) b) :
    ShortPath a b := by
  obtain ⟨n,e,ok⟩ := h
  refine ⟨n+1,e,?_⟩
  intro i hi
  cases i with
  | zero => exact ⟨live,slot⟩
  | succ i => exact ok i (Nat.lt_of_succ_lt_succ hi)

private theorem md : (program.node 1470).b = false ∧ (program.node 1470).j = 0 ∧
    (program.node 1470).yes = 1471 ∧ (program.node 1470).no = 1472 := by decide +kernel
private theorem mi : (program.node 1471).b = true ∧ (program.node 1471).j = 6 ∧
    (program.node 1471).yes = 1470 := by decide +kernel

private theorem pass (o s : Nat) :
    ShortPath (1470,moving o s) (1472,moving 0 (s+o)) := by
  induction o generalizing s with
  | zero =>
    apply back _ _ (by change 1470 ≠ program.halt; decide +kernel) (by change (program.node 1470).j.val < 7; decide +kernel)
    have e : next program (1470,moving 0 s) = (1472,moving 0 s) := by
      simp only [next,md.1,md.2.1,Node.dst,md.2.2.2,movedec]
      rfl
    rw [e]
    exact ⟨0,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    apply back _ _ (by change 1470 ≠ program.halt; decide +kernel) (by change (program.node 1470).j.val < 7; decide +kernel)
    have f : next program (1470,moving (n+1) s) = (1471,moving n s) := by
      simp only [next,md.1,md.2.1,Node.dst,md.2.2.1,movedec]
      rfl
    rw [f]
    apply back _ _ (by change 1471 ≠ program.halt; decide +kernel) (by change (program.node 1471).j.val < 7; decide +kernel)
    have g : next program (1471,moving n s) = (1470,moving n (s+1)) := by
      simp only [next,mi.1,mi.2.1,Node.dst,mi.2.2,moveinc]
      rfl
    rw [g,show s+n.succ=s+1+n by omega]
    exact ih (s+1)

def second : State := (1472,moving 0 49)

theorem first_to_second : ShortPath first second := by
  have he : regs = moving 49 0 := by
    funext j
    unfold moving
    by_cases h : j = 0
    · subst j
      rfl
    · by_cases k : j = 6
      · subst j
        rfl
      · simp [h,k]
  rw [first,he]
  exact pass 49 0
#print axioms first_to_second
end Wall
