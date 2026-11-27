module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid59_raw : mid59.length = 48 := by decide +kernel
theorem data_mid59_raw : sourceMatches 2872 mid59 = true := by decide +kernel
end P200.Source
