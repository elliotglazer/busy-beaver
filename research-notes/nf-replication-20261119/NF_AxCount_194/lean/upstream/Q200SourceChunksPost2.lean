module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_post2_raw : post2.length = 25 := by decide +kernel
theorem data_post2_raw : sourceMatches 3421 post2 = true := by decide +kernel
end P200.Source
