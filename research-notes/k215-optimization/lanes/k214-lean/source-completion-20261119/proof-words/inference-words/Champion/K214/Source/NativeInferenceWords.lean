module
public import Champion.K214.Source.NativeWords

/-! Literal K214 push, closed generalization and MP words, including exact halt tails. -/

@[expose] public section
namespace K214.Source.ProofWords
open M6.Source M6.Source.Cantor K214.Numeric PA196.Logic

def push : List Enumeration.Command :=
  ([.ax 0 0 0] ++ List.replicate 8 .shift) ++ [.mp 0]

/-- Push retains any top, including one, and clears both actual caches. -/
theorem push_total (t w d h : Nat) :
    executeWord push ⟨t,w,d,h⟩ = .normal ⟨0,pair t w,0,0⟩ := by
  have hg : AXCode.wim (rho8 d 0 h d) 0 ≠ wal d h := by
    intro he
    change 4 * pair (rho8 d 0 h d) 0 = 4 * pair h d + 2 at he
    omega
  rw [push, executeWord_append, ax_shift8]
  simp only [Nat.add_zero, executeWord, executeCommand, mpOutput, Nat.zero_add,
    hg, ↓reduceIte]

def generalize (i : Nat) : List Enumeration.Command :=
  ((push ++ offset i) ++ [.shift]) ++ ([.ax i 0 0] ++ List.replicate 9 .shift)

/-- Closed GEN is total even with arbitrary incoming cache contents. -/
theorem generalize_total (i a w d h : Nat) :
    executeWord (generalize i) ⟨a,w,d,h⟩ = .normal ⟨wal i a,w,0,0⟩ := by
  have hs : executeWord [.shift] ⟨0,pair a w,i,0⟩ = .normal ⟨0,w,i,a⟩ := by
    simp only [executeWord, command_shift_pair, show (0:Nat)+0 ≠ 1 by decide]
  exact append_normal _ _ _ _ _
    (append_normal _ _ _ _ _
      (append_normal _ _ _ _ _ (push_total a w d h) (offset_total i (pair a w))) hs)
    (ax_shift9 i 0 0 0 w i a)

/-- Ten shifts remove one existing item, independently of the AX parameters. -/
theorem ax_shift10 (c x y t a w d h : Nat) :
    executeWord ([.ax c x y] ++ List.replicate 10 .shift) ⟨t,pair a w,d,h⟩ =
      .normal ⟨t,w,0,a⟩ := by
  have hl : List.replicate 10 Enumeration.Command.shift =
      List.replicate 9 .shift ++ [.shift] := rfl
  have hs : wal d h+t ≠ 1 := by
    have hv := universal_ge_two d h
    omega
  rw [hl, ← List.append_assoc, executeWord_append, ax_shift9]
  simp only [executeWord, command_shift_pair, hs]

theorem command_mp_success (a b w : Nat) :
    executeCommand (.mp b) ⟨a,w,0,wim a b⟩ = .normal ⟨b,pair 0 w,b,0⟩ := by
  simp only [executeCommand, mpOutput, Nat.zero_add, AXCode.wim,
    implication, wim, ↓reduceIte]

theorem command_shift_halt (t w d h : Nat) (hs : t+h=1) :
    executeCommand .shift ⟨t,w,d,h⟩ = .halted ⟨h,w,d,0⟩ := by
  simp only [executeCommand, hs, ↓reduceIte]

/-- This is exactly the unconsumed suffix after the second Shift halts. -/
def mpRemainder (b : Nat) : List Enumeration.Command :=
  [.mp b] ++ ([.ax b 0 0] ++ List.replicate 10 .shift)

def mpSuffix (b : Nat) : List Enumeration.Command := [.shift,.shift] ++ mpRemainder b

/-- Both argument slots remain in their actual raw locations when antecedent one halts. -/
theorem mpSuffix_halt (b w : Nat) :
    executeWord (mpSuffix b) ⟨0,pair 1 (pair (wim 1 b) w),0,0⟩ =
      .halted (mpRemainder b) ⟨1,pair (wim 1 b) w,0,0⟩ := by
  simp only [mpSuffix, List.cons_append, List.nil_append, executeWord,
    command_shift_pair, show (0:Nat)+0 ≠ 1 by decide,
    command_shift_halt, show (0:Nat)+1=1 by rfl]

/-- Otherwise MP returns the consequent and restores exactly the caller's stack. -/
theorem mpSuffix_normal (a b w : Nat) (ha : a ≠ 1) :
    executeWord (mpSuffix b) ⟨0,pair a (pair (wim a b) w),0,0⟩ =
      .normal ⟨b,w,0,0⟩ := by
  have hs : executeWord [.shift,.shift,.mp b]
      ⟨0,pair a (pair (wim a b) w),0,0⟩ = .normal ⟨b,pair 0 w,b,0⟩ := by
    have hguard : 0+a ≠ 1 := by simpa only [Nat.zero_add] using ha
    simp only [executeWord, command_shift_pair, show (0:Nat)+0 ≠ 1 by decide,
      hguard, command_mp_success]
  have ht := ax_shift10 b 0 0 b 0 w b 0
  simpa only [mpSuffix, mpRemainder, List.append_assoc] using
    append_normal _ _ _ _ _ hs ht

/-- Complete unconditional MP-word execution, retaining the actual early-halt tail. -/
theorem mpSuffix_result (a b w : Nat) :
    executeWord (mpSuffix b) ⟨0,pair a (pair (wim a b) w),0,0⟩ =
      if a=1 then .halted (mpRemainder b) ⟨a,pair (wim a b) w,0,0⟩
      else .normal ⟨b,w,0,0⟩ := by
  by_cases ha : a=1
  · subst a
    simpa only [↓reduceIte] using mpSuffix_halt b w
  · simpa only [ha, ↓reduceIte] using mpSuffix_normal a b w ha

/-- Appending work never consumes that work after an actual early halt. -/
theorem mpSuffix_append_result (a b w : Nat) (tail : List Enumeration.Command) :
    executeWord (mpSuffix b ++ tail) ⟨0,pair a (pair (wim a b) w),0,0⟩ =
      if a=1 then .halted (mpRemainder b ++ tail) ⟨a,pair (wim a b) w,0,0⟩
      else executeWord tail ⟨b,w,0,0⟩ := by
  rw [executeWord_append, mpSuffix_result]
  by_cases ha : a=1 <;> simp only [ha, ↓reduceIte]

def savedMP (b : Nat) : List Enumeration.Command := push ++ mpSuffix b

/-- A concrete caller consumes push and MP, with no clean-cache premise. -/
theorem savedMP_result (a b w d h : Nat) :
    executeWord (savedMP b) ⟨a,pair (wim a b) w,d,h⟩ =
      if a=1 then .halted (mpRemainder b) ⟨a,pair (wim a b) w,0,0⟩
      else .normal ⟨b,w,0,0⟩ := by
  rw [savedMP, executeWord_append, push_total]
  exact mpSuffix_result a b w

theorem savedMP_append_result (a b w d h : Nat) (tail : List Enumeration.Command) :
    executeWord (savedMP b ++ tail) ⟨a,pair (wim a b) w,d,h⟩ =
      if a=1 then .halted (mpRemainder b ++ tail) ⟨a,pair (wim a b) w,0,0⟩
      else executeWord tail ⟨b,w,0,0⟩ := by
  rw [savedMP, List.append_assoc, executeWord_append, push_total]
  exact mpSuffix_append_result a b w tail

end K214.Source.ProofWords
