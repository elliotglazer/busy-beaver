module
public import Q201SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
open NF192.Emitter
open C201.Literal
theorem len_mid50_raw : mid50.length = 48 := by decide +kernel
theorem data_mid50_raw : sourceMatches 2440 mid50 = true := by decide +kernel
end P201.Source
