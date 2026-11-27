module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid29_raw : mid29.length = 48 := by decide +kernel
theorem data_mid29_raw : sourceMatches 1432 mid29 = true := by decide +kernel
end P200.Source
