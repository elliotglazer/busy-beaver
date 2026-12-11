module
public import JRelation
@[expose] public section
namespace ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm ZfcIndependentTm.Bootloader
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jFwd_0 : checkFinRange jFwd 0 128 = true := by decide +kernel
theorem jFwd_512 : checkFinRange jFwd 512 128 = true := by decide +kernel
theorem jFwd_1024 : checkFinRange jFwd 1024 128 = true := by decide +kernel
theorem jFwd_1536 : checkFinRange jFwd 1536 128 = true := by decide +kernel
theorem jFwd_2048 : checkFinRange jFwd 2048 128 = true := by decide +kernel
theorem jRev_0 : checkFinRange jRev 0 128 = true := by decide +kernel
theorem jRev_512 : checkFinRange jRev 512 128 = true := by decide +kernel
theorem jRev_1024 : checkFinRange jRev 1024 128 = true := by decide +kernel
theorem jRev_1536 : checkFinRange jRev 1536 128 = true := by decide +kernel
theorem jRev_2048 : checkFinRange jRev 2048 128 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
