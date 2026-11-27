module
public import Q201SourceChunksBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
open NF192.Emitter
open C201.Literal
theorem len_pre0_raw : pre0.length = 40 := by decide +kernel
theorem data_pre0_raw : sourceMatches 0 pre0 = true := by decide +kernel
end P201.Source
