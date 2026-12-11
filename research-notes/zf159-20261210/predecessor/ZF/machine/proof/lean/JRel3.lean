module
public import JRelation
@[expose] public section
namespace ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm ZfcIndependentTm.Bootloader
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jFwd_384 : checkFinRange jFwd 384 128 = true := by decide +kernel
theorem jFwd_896 : checkFinRange jFwd 896 128 = true := by decide +kernel
theorem jFwd_1408 : checkFinRange jFwd 1408 128 = true := by decide +kernel
theorem jFwd_1920 : checkFinRange jFwd 1920 128 = true := by decide +kernel
theorem jFwd_2432 : checkFinRange jFwd 2432 62 = true := by decide +kernel
theorem jRev_384 : checkFinRange jRev 384 128 = true := by decide +kernel
theorem jRev_896 : checkFinRange jRev 896 128 = true := by decide +kernel
theorem jRev_1408 : checkFinRange jRev 1408 128 = true := by decide +kernel
theorem jRev_1920 : checkFinRange jRev 1920 128 = true := by decide +kernel
theorem jRev_2432 : checkFinRange jRev 2432 64 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
