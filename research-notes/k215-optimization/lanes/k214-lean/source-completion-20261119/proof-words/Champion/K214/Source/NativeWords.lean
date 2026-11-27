module
public import Champion.K214.Source.CommandWords

/-! Concrete words for the literal K214 AX, Shift and MP operations.
No PA196 AX or proof-calculus theorem is used. -/

@[expose] public section
namespace K214.Source.ProofWords
open M6.Source M6.Source.Cantor K214.Numeric PA196.Logic

theorem append_normal (cs ds : List Enumeration.Command)
    (s middle out : PA196.Commands.Store)
    (hc : executeWord cs s = .normal middle)
    (hd : executeWord ds middle = .normal out) :
    executeWord (cs ++ ds) s = .normal out := by
  rw [executeWord_append, hc]
  exact hd

theorem command_ax (c x y : Nat) (s : PA196.Commands.Store) :
    executeCommand (.ax c x y) s = .normal (nativeAxOutput c x y s) := rfl

theorem command_shift_pair (t h a w d : Nat) (hs : t+h ≠ 1) :
    executeCommand .shift ⟨t,pair a w,d,h⟩ = .normal ⟨h,w,d,a⟩ := by
  simp only [executeCommand, hs, ↓reduceIte, decode_pair]

theorem command_shift_even_pair (t h a w d : Nat)
    (ht : t % 2 = 0) (hh : h % 2 = 0) :
    executeCommand .shift ⟨t,pair a w,d,h⟩ = .normal ⟨h,w,d,a⟩ :=
  command_shift_pair t h a w d (even_sum_ne_one t h ht hh)

/-- The reset clears both caches; its actual new top and stack are retained. -/
def reset : List Enumeration.Command := [.ax 0 0 0]

def resetStore (s : PA196.Commands.Store) : PA196.Commands.Store :=
  nativeAxOutput 0 0 0 s

theorem reset_normal (s : PA196.Commands.Store) :
    executeWord reset s = .normal (resetStore s) := rfl

theorem reset_store (s : PA196.Commands.Store) :
    resetStore s =
      ⟨gateValue s.h s.d 0,
       (nativeHeads s.d s.h 0 s.d s.h ++ [s.t]).foldr pair s.w,0,0⟩ := by
  simp only [resetStore, nativeAxOutput, Nat.add_zero]

/-- All eight shifts are safe even when the incoming saved top equals one. -/
theorem ax_shift8 (c x y t w d h : Nat) :
    executeWord ([.ax c x y] ++ List.replicate 8 .shift) ⟨t,w,d,h⟩ =
      .normal ⟨rho8 (d+x) c (h+y) d,pair t w,0,wal d h⟩ := by
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
    List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
    List.foldr_cons, List.foldr_nil, command_shift_even_pair, gateValue_even,
    head6, nativeHead5, head4, head3, head2, head1, rho8, wex, wn,
    implication_even, universal_even, Nat.zero_mod]

theorem ax_shift9 (c x y t w d h : Nat) :
    executeWord ([.ax c x y] ++ List.replicate 9 .shift) ⟨t,w,d,h⟩ =
      .normal ⟨wal d h,w,0,t⟩ := by
  have hl : List.replicate 9 Enumeration.Command.shift =
      List.replicate 8 .shift ++ [.shift] := rfl
  rw [hl, ← List.append_assoc, executeWord_append, ax_shift8]
  simp only [executeWord, command_shift_even_pair, rho8,
    implication_even, universal_even]

def pop : List Enumeration.Command := [.ax 0 0 0] ++ List.replicate 10 .shift

/-- Pop preserves any top and consumes one actual Cantor stack item. -/
theorem pop_total (t a w d h : Nat) :
    executeWord pop ⟨t,pair a w,d,h⟩ = .normal ⟨t,w,0,a⟩ := by
  have hl : List.replicate 10 Enumeration.Command.shift =
      List.replicate 9 .shift ++ [.shift] := rfl
  have hs : wal d h+t ≠ 1 := by
    have hv := universal_ge_two d h
    omega
  rw [pop, hl, ← List.append_assoc, executeWord_append, ax_shift9]
  simp only [executeWord, command_shift_pair, hs]

def pops : Nat → List Enumeration.Command
  | 0 => []
  | n+1 => pop ++ pops n

theorem pops_stack (xs : List Nat) (t a w d h : Nat) :
    executeWord (pops (xs.length+1)) ⟨t,(xs++[a]).foldr pair w,d,h⟩ =
      .normal ⟨t,w,0,a⟩ := by
  induction xs generalizing d h with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, pops, List.append_nil,
      List.nil_append, List.foldr_cons, List.foldr_nil] using pop_total t a w d h
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, List.foldr_cons, pops,
      executeWord_append, pop_total]
    simpa only [pops, executeWord_append] using ih 0 x

def discard : List Enumeration.Command :=
  [.mp 1] ++ ([.ax 1 0 0] ++ List.replicate 9 .shift) ++ [.mp 0]

/-- Discard changes neither the caller's stack nor the clean-cache boundary. -/
theorem discard_total (t w : Nat) :
    executeWord discard ⟨t,w,0,0⟩ = .normal ⟨0,w,0,0⟩ := by
  have he : AXCode.wim t 1 ≠ 0 := by
    intro hz
    have hz' := (implication_zero_iff t 1).mp hz
    omega
  have first : executeWord [.mp 1] ⟨t,w,0,0⟩ = .normal ⟨0,w,1,0⟩ := by
    simp only [executeWord, executeCommand, mpOutput, Nat.zero_add, he, ↓reduceIte]
  have last : executeWord [.mp 0] ⟨wal 1 0,w,0,0⟩ = .normal ⟨0,w,0,0⟩ := by
    have hg : AXCode.wim (wal 1 0) 0 ≠ 0 := by
      intro hz
      have hz' := (implication_zero_iff (wal 1 0) 0).mp hz
      have hv := universal_ge_two 1 0
      omega
    simp only [executeWord, executeCommand, mpOutput, Nat.zero_add, hg, ↓reduceIte]
  exact append_normal _ _ _ _ _
    (append_normal _ _ _ _ _ first (ax_shift9 1 0 0 0 w 1 0)) last

def offset (u : Nat) : List Enumeration.Command := if u=0 then [] else [.mp u]

theorem offset_total (u w : Nat) :
    executeWord (offset u) ⟨0,w,0,0⟩ = .normal ⟨0,w,u,0⟩ := by
  by_cases hu : u=0
  · simp only [offset, hu, ↓reduceIte, executeWord]
  · have he : AXCode.wim 0 u ≠ 0 := by
      intro hz
      exact hu ((implication_zero_iff 0 u).mp hz).2
    simp only [offset, hu, ↓reduceIte, executeWord, executeCommand,
      mpOutput, Nat.zero_add, he]

/-- The exact final detector, including its raw stack effect on the normal branch. -/
theorem detector (a w : Nat) :
    executeWord [.shift] ⟨a,w,0,0⟩ =
      if a=1 then .halted [] ⟨0,w,0,0⟩
      else .normal ⟨0,(decode w).2,0,(decode w).1⟩ := by
  by_cases ha : a=1 <;>
    simp only [executeWord, executeCommand, Nat.add_zero, ha, ↓reduceIte]

end K214.Source.ProofWords
