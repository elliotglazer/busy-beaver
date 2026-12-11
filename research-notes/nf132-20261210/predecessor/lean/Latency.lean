import Tight

namespace Micro
open CountUp (pair stack)
open Port133 (raw133 first)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- One graph instruction can add at most one unit to a fixed slot.
theorem tick_bound (u : Wall.State) (j : Wall.Slot) :
    (Wall.next Wall.program u).2 j ≤ u.2 j + 1 := by
  let d := Wall.program.node u.1
  change Wall.upd u.2 d.j d.b j ≤ _
  unfold Wall.upd
  by_cases h : j=d.j
  · rw [ite_eq_left h,h]
    cases d.b <;> simp [Unary.after] <;> omega
  · rw [ite_eq_right h]
    exact Nat.le_succ _

theorem walk_bound (u : Wall.State) (j : Wall.Slot) (n : Nat) :
    (Wall.walk Wall.program n u).2 j ≤ u.2 j + n := by
  induction n generalizing u with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Wall.walk]
    have b := tick_bound u j
    have c := ih (Wall.next Wall.program u)
    omega

theorem stack_time {n : Nat} (eq : Wall.walk Wall.program n Wall.first = before) :
    stack raw133 ≤ n := by
  have h := walk_bound Wall.first 6 n
  have z : Wall.first.2 6 = 0 := by rfl
  rw [eq,z,Nat.zero_add,before,fieldS,Port133.after_eq] at h
  exact h

-- If the residual stack has at least 2·2^m units, another pairing together
-- with its half-square term doubles m. No encoding of the huge result is needed.
theorem grow (x y m : Nat) (h : 2 * 2^m ≤ y) :
    2 * 2^(m+m) ≤ pair x y := by
  have s : 2 * 2^m ≤ x+y := Nat.le_trans h (Nat.le_add_left _ _)
  have t := Nat.mul_le_mul s (Nat.le.step s)
  have u : 2 * 2^(m+m) * 2 = 2 * 2^m * (2 * 2^m) := by
    rw [Nat.pow_add]
    ac_rfl
  unfold pair
  apply Nat.le_trans _ (Nat.le_add_right _ y)
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (u ▸ t)

theorem grow_stack (l tail : List Nat) (m : Nat) (h : 2 * 2^m ≤ stack tail) :
    2 * 2^(m*2^l.length) ≤ stack (l++tail) := by
  induction l with
  | nil => simpa
  | cons x l ih =>
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two,List.cons_append,stack]
    exact grow x _ _ ih

-- Keep m symbolic throughout. This prevents the evaluator from trying
-- to allocate a numeral with more than two quintillion bits.
theorem grow_at (l tail : List Nat) (m : Nat) (size : m = 4*2^l.length)
    (h : stack tail = 49) : 2 * 2^m ≤ stack (l++tail) := by
  rw [size]
  exact grow_stack l tail 4 (by rw [h];decide)

theorem long_stack {m : Nat} (size : m = 4*2^59) :
    2 * 2^m ≤ stack raw133 := by
  have front : (raw133.take 59).length = 59 := by rfl
  have tail : raw133.drop 59 = Port133.tail133 := by rfl
  have eqn : stack (raw133.drop 59) = 49 := by rw [tail,Port133.code49]
  have a := grow_at (raw133.take 59) (raw133.drop 59) m (by rw [front,size]) eqn
  rw [List.take_append_drop] at a
  exact a

theorem latency133 {t m : Nat} (h : (Boot.run t ⟨0,0,0,0⟩).q = 133)
    (size : m = 4*2^59) :
    ∃ k, k + 311720 + 2 * 2^m ≤ t ∧ (Port133.walk first k).1 = true := by
  obtain ⟨n,e,p⟩ := short_prefix
  obtain ⟨k,hk,g⟩ := time133 e p h
  have b := Nat.le_trans (long_stack size) (stack_time e)
  have carry (a n j r : Nat) (d : a ≤ n) (f : j+311720+n ≤ r) : j+311720+a ≤ r := by omega
  exact ⟨k,carry (2*2^m) n k t b hk,g⟩

#print axioms stack_time
#print axioms long_stack
#print axioms latency133
end Micro
