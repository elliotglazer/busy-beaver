module
public import P201MachineSource
@[expose] public section
namespace P201.Source
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem low_endpoint : (lowKey (siteAt 0) == 2^39) = true := by decide +kernel
theorem high_endpoint : (highKey (siteAt (siteCount-1)) == 2^40) = true := by decide +kernel
end P201.Source
