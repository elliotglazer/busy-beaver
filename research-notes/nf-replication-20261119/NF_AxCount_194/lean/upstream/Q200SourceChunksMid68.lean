module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid68_raw : mid68.length = 21 := by decide +kernel
theorem data_mid68_raw : sourceMatches 3304 mid68 = true := by decide +kernel
end P200.Source
