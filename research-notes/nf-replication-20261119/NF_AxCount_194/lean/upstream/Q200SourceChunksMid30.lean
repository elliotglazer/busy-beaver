module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid30_raw : mid30.length = 48 := by decide +kernel
theorem data_mid30_raw : sourceMatches 1480 mid30 = true := by decide +kernel
end P200.Source
