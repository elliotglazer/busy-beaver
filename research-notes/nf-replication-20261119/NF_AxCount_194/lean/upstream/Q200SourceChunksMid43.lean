module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid43_raw : mid43.length = 48 := by decide +kernel
theorem data_mid43_raw : sourceMatches 2104 mid43 = true := by decide +kernel
end P200.Source
