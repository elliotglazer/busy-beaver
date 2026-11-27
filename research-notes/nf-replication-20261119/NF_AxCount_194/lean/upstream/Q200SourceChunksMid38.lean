module
public import Q200SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
open NF192.Emitter
open C200.Literal
theorem len_mid38_raw : mid38.length = 48 := by decide +kernel
theorem data_mid38_raw : sourceMatches 1864 mid38 = true := by decide +kernel
end P200.Source
