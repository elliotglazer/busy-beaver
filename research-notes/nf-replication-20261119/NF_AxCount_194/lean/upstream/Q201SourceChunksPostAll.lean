module
public import Q201SourceChunksPost0
public import Q201SourceChunksPost1
public import Q201SourceChunksPost2
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
open NF192.Emitter
open C201.Literal
theorem length_post_raw : post.length = 121 := by simp only [post,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,Nat.reduceAdd,sourceMatches_append,sourceMatches_empty,Bool.and_true,len_post0_raw,len_post1_raw,len_post2_raw,data_post0_raw,data_post1_raw,data_post2_raw]
theorem match_post_raw : sourceMatches 3325 post = true := by simp only [post,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,Nat.reduceAdd,sourceMatches_append,sourceMatches_empty,Bool.and_true,len_post0_raw,len_post1_raw,len_post2_raw,data_post0_raw,data_post1_raw,data_post2_raw]
#print axioms match_post_raw
end P201.Source
