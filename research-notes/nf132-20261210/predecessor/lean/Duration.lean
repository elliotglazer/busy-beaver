import Prefix

namespace Micro
open Wall (program)
open Unary (Cell lift)

-- An active live arithmetic label cannot already be halted. Such a label
-- reaches its nonterminal selector and physical halting is absorbing.
theorem awake {g : Wall.Graph} {s : Wall.State} {a : Cell} {p : Nat}
    (e : Wall.active g s.1 s.2 p a) (ne : s.1 ≠ g.halt) : a.q ≠ 133 := by
  rw [Wall.active,ite_eq_right ne] at e
  obtain ⟨m,t,u⟩ := e.2.2 0
  intro halt
  rw [Unary.absorbed (s:=lift a 0) halt] at u
  have q : a.q=(g.node s.1).sel := congrArg Boot.Ray.q u
  have j := (g.node s.1).j.isLt
  unfold Wall.Node.sel Unary.selector Unary.base at q
  split at q <;> omega

-- Looking through k graph transitions suffices to rule out a physical halt
-- through k literal transitions. Only positive progress is needed.
theorem graph_live_for {g : Wall.Graph} (closed : Wall.Closed g)
    {s : Wall.State} {a : Cell} {p : Nat} (e : Wall.active g s.1 s.2 p a)
    (x : Int) (k : Nat) (h : ∀ j, j ≤ k → (Wall.walk g j s).1 ≠ g.halt) :
    (Boot.run k (lift a x)).q ≠ 133 := by
  induction k generalizing s a p x with
  | zero => exact awake (s:=s) e (h 0 (Nat.le_refl _))
  | succ k ih =>
    obtain ⟨b,r,prog,f⟩ := Wall.advance closed s e (h 0 (Nat.zero_le _))
    obtain ⟨m,hm,y,u⟩ := prog x
    have endLive := ih (s:=Wall.next g s) f y (fun j hj => h (j+1) (Nat.succ_le_succ hj))
    have joined : (Boot.run (m+k) (lift a x)).q ≠ 133 := by
      rw [Boot.add,u]
      exact endLive
    exact Unary.live_prefix joined (k+1) (by omega)

#print axioms graph_live_for
end Micro
