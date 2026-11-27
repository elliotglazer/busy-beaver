module
public import Q200SourceChunksPre0
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem length_pre_raw : pre.length = 40 := by simp only [pre,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,Nat.reduceAdd,sourceMatches_append,sourceMatches_empty,Bool.and_true,len_pre0_raw,data_pre0_raw]
theorem match_pre_raw : sourceMatches 0 pre = true := by simp only [pre,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,Nat.reduceAdd,sourceMatches_append,sourceMatches_empty,Bool.and_true,len_pre0_raw,data_pre0_raw]
#print axioms match_pre_raw
end P200.Source
