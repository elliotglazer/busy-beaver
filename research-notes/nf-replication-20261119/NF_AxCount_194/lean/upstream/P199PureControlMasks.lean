module
public import P199MachineCanonicalControlMasks
public import P199MachineSourceTargets
public import P199MachineSourceBounds
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P199.CanonicalControl
open Control Frame BitsWord
private def dirs (p n : Nat) : List Bool := (List.range n).map fun i => p.testBit (n-(i+1))
private theorem dirs_succ (p n : Nat) : dirs p (n+1) = p.testBit n :: dirs p n := by
  unfold dirs
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_sub_add_right,Nat.sub_zero]
private theorem code_dirs (p n : Nat) : encode (dirs p n) =
    (List.range n).foldl (fun acc j => 2*acc + (if p.testBit j then 1 else 0)) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dirs_succ,encode,List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,←ih]
    cases p.testBit n <;> simp [Bool.toNat] <;> omega
private theorem code_pad (xs : List Bool) (n : Nat) : encode (xs ++ List.replicate n false) = encode xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,encode,ih]
  | cons x xs ih => simp only [List.cons_append,encode,ih]
private theorem complete_depth (pc : Nat) (h : pc < Source.siteCount) :
    (Source.siteAt pc).depth ≤ 44 := by
  have all := (Bool.and_eq_true_iff.mp Source.complete_ordered_prefix_code).2
  have one := List.all_eq_true.mp all pc (List.mem_range.mpr h)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at one
  omega
private theorem encode_prefix (xs : List Bool) : encode (List.replicate 8 false ++ (true :: xs)) = 2^8 + 2^9*encode xs := by
  change (0 + 2*(0 + 2*(0 + 2*(0 + 2*(0 + 2*(0 + 2*(0 + 2*(0 + 2*(1 + 2*encode xs))))))))) = _
  omega
private theorem word_mask (pc : Nat) : encode (windowWord pc) = pathMask (Source.siteAt pc).address := by
  change encode (List.replicate 8 false ++ (true :: addressBits pc) ++ List.replicate _ false) = _
  rw [code_pad,encode_prefix]
  have same : addressBits pc = dirs (Source.siteAt pc).address (Source.siteAt pc).depth := rfl
  rw [same,code_dirs]
  rfl
private theorem target_in_range (pc : Nat) (hi : pc < Source.siteCount) (ctrl : isControl (Source.siteAt pc) = true) :
    Source.destination (targetAddress (Source.siteAt pc)) < Source.siteCount := by
  apply jump_target_valid hi
  rw [Source.program,if_pos hi]
  rcases Bool.or_eq_true_iff.mp ctrl with h | h
  all_goals
    have p := beq_iff_eq.mp h
    simp [Source.decode,targetAddress,p,Source.Primitive.inc,Source.Primitive.dec,Source.Primitive.brk]
theorem mask_all (pc : Nat) (hi : pc < 3446) : maskCheck pc = true := by
  apply decide_eq_true
  refine ⟨?_,word_mask pc,target_in_range pc hi⟩
  simpa only [addressBits,List.length_map,List.length_range] using complete_depth pc hi
end P199.CanonicalControl
#print axioms P199.CanonicalControl.mask_all
