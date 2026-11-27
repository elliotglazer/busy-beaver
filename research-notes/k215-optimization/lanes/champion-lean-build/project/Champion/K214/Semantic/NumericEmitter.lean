module
public import Champion.K214.Semantic.NumericSeed

/-!
The exact K214 AX head stack and the arithmetic safety facts needed by its
Shift selectors. The accepted source swaps all D/H occurrences in head 5.
The other heads retain their actual register order; in particular logical
heads 3 and 4 receive H,D,A, not the command API's displayed D,A,H order.
This proves the tag/size premises, not the primitive source simulation.
-/

@[expose] public section
namespace K214.Numeric

open PA196.Logic (wim wal weq wn wex head1 head2 head3 head4 head6 rho8)

/-- Accepted H5: the quantified variable is H and the equality is H=D. -/
def nativeHead5 (D H : Nat) : Nat := wex H (weq H D)

/-- Top-to-bottom AX stack; the saved incoming top is appended separately. -/
def nativeHeads (D H A d h : Nat) : List Nat :=
  [head6 D A H, nativeHead5 D H, head4 H D A, head3 H D A,
   head2 D A H, head1 D H, rho8 D A H d, wal d h]

/-- The actual collision branch returns zero; it does not emit an invalid gate. -/
def gateValue (a b c : Nat) : Nat :=
  if c = a ∨ c = b then 0 else gateCode a b c

theorem nativeHeads_length (D H A d h : Nat) :
    (nativeHeads D H A d h).length = 8 := rfl

/-- Position seven is the unchanged generalization row. -/
theorem nativeHeads_generalization (D H A d h : Nat) :
    (nativeHeads D H A d h)[7]'(by rw [nativeHeads_length]; decide) = wal d h := rfl

theorem implication_even (a b : Nat) : wim a b % 2 = 0 := by
  simp [wim, Nat.mul_mod]

theorem universal_even (a b : Nat) : wal a b % 2 = 0 := by
  simp [wal, Nat.add_mod, Nat.mul_mod]

theorem universal_ge_two (a b : Nat) : 2 ≤ wal a b := by
  unfold wal
  omega

/-- All eight actual heads are even, for unrestricted incoming register values. -/
theorem nativeHeads_even (D H A d h n : Nat)
    (hn : n ∈ nativeHeads D H A d h) : n % 2 = 0 := by
  simp only [nativeHeads, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [head1, head2, head3, head4, nativeHead5, head6, rho8,
      wex, wn, implication_even, universal_even]

/-- The gate is even in both the valid and the collision cases. -/
theorem gateValue_even (a b c : Nat) : gateValue a b c % 2 = 0 := by
  unfold gateValue
  split
  · rfl
  · simp only [gateCode, wn, implication_even]

theorem even_sum_ne_one (a b : Nat) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    a + b ≠ 1 := by
  omega

/-- The immediate Shift after AX cannot halt: AX resets H to zero. -/
theorem gateValue_shift_safe (a b c : Nat) : gateValue a b c + 0 ≠ 1 :=
  even_sum_ne_one _ _ (gateValue_even a b c) (by decide)

/-- Each head-to-head Shift is safe, including transitions from a zero register. -/
theorem nativeHead_shift_safe (D H A d h n previous : Nat)
    (hn : n ∈ nativeHeads D H A d h) (hp : previous % 2 = 0) :
    previous + n ≠ 1 :=
  even_sum_ne_one _ _ hp (nativeHeads_even D H A d h n hn)

/-- The final generalization row cannot halt against any saved incoming top. -/
theorem generalization_saved_shift_safe (d h saved : Nat) : wal d h + saved ≠ 1 := by
  have hge := universal_ge_two d h
  omega

end K214.Numeric
