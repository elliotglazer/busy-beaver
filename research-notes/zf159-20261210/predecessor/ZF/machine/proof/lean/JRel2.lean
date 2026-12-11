module
public import JRelation
@[expose] public section
namespace ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm ZfcIndependentTm.Bootloader
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jFwd_256 : checkFinRange jFwd 256 128 = true := by decide +kernel
theorem jFwd_768 : checkFinRange jFwd 768 128 = true := by decide +kernel
theorem jFwd_1280 : checkFinRange jFwd 1280 128 = true := by decide +kernel
theorem jFwd_1792 : checkFinRange jFwd 1792 128 = true := by decide +kernel
theorem jFwd_2304 : checkFinRange jFwd 2304 128 = true := by decide +kernel
theorem jRev_256 : checkFinRange jRev 256 128 = true := by decide +kernel
theorem jRev_768 : checkFinRange jRev 768 128 = true := by decide +kernel
theorem jRev_1280 : checkFinRange jRev 1280 128 = true := by decide +kernel
theorem jRev_1792 : checkFinRange jRev 1792 128 = true := by decide +kernel
theorem jRev_2304 : checkFinRange jRev 2304 128 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
