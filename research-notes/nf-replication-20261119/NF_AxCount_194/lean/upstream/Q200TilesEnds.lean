module
public import P200MachineSource
@[expose] public section
namespace P200.Source
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem low_endpoint : (lowKey (siteAt 0) == 2^44) = true := by decide +kernel
theorem high_endpoint : (highKey (siteAt (siteCount-1)) == 2^45) = true := by decide +kernel
end P200.Source
