module
public import Q201SourceChunksPreAll
public import Q201SourceChunksMidAll
public import Q201SourceChunksPostAll
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
open NF192.Emitter
open C201.Literal
theorem literal_decode_all (i : Nat) (h : i < 3446) : program i = C201.Raw.program i := by
  unfold C201.Raw.program C201.Literal.program
  split
  · simpa only [Nat.zero_add] using (sourceMatches_at match_pre_raw (i:=i) (by rw [length_pre_raw]; omega) .halt)
  · split
    · have back : 40+(i-40) = i := by omega
      simpa only [back] using (sourceMatches_at match_mid_raw (i:=i-40) (by rw [length_mid_raw]; omega) .halt)
    · have back : 3325+(i-3325) = i := by omega
      simpa only [back] using (sourceMatches_at match_post_raw (i:=i-3325) (by rw [length_post_raw]; omega) (.jump i))
#print axioms literal_decode_all

end P201.Source
