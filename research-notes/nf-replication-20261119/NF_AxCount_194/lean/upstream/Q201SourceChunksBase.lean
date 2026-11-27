module
public import P201MachineSource
public import C201Raw
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
open NF192.Emitter
open C201.Literal

def sourceMatches (lo : Nat) : List Instruction → Bool
  | [] => true
  | a::l => decide (program lo = C201.Raw.asCommand a) && sourceMatches (lo+1) l

theorem sourceMatches_empty (lo : Nat) : sourceMatches lo [] = true := rfl
theorem sourceMatches_append (l t : List Instruction) (lo : Nat) :
    sourceMatches lo (l++t) = (sourceMatches lo l && sourceMatches (lo+l.length) t) := by
  induction l generalizing lo with
  | nil => simp [sourceMatches]
  | cons a l ih =>
    simp only [List.cons_append,List.length_cons,sourceMatches,ih]
    rw [Bool.and_assoc]
    have off : lo+1+l.length = lo+(l.length+1) := by omega
    rw [off]
theorem sourceMatches_at {l : List Instruction} {lo i : Nat} (h : sourceMatches lo l = true)
    (hi : i < l.length) (d : Instruction) : program (lo+i) = C201.Raw.asCommand (l.getD i d) := by
  induction l generalizing lo i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using of_decide_eq_true one
    | succ i =>
      have eqo : lo+(i+1) = lo+1+i := by omega
      rw [eqo]
      exact ih tail (by simpa using hi)

end P201.Source
