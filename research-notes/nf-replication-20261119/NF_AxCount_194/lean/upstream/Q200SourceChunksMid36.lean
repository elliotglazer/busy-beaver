module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid36_raw : mid36.length = 48 := by decide +kernel
theorem data_mid36_raw : sourceMatches 1768 mid36 = true := by decide +kernel
end P200.Source
