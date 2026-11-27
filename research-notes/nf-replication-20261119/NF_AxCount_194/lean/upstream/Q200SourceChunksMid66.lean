module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid66_raw : mid66.length = 48 := by decide +kernel
theorem data_mid66_raw : sourceMatches 3208 mid66 = true := by decide +kernel
end P200.Source
