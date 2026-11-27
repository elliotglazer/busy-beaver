module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid35_raw : mid35.length = 48 := by decide +kernel
theorem data_mid35_raw : sourceMatches 1720 mid35 = true := by decide +kernel
end P200.Source
