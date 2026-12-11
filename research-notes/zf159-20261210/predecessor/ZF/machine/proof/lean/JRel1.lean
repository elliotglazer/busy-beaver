module
public import JRelation
@[expose] public section
namespace ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm ZfcIndependentTm.Bootloader
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jFwd_128 : checkFinRange jFwd 128 128 = true := by decide +kernel
theorem jFwd_640 : checkFinRange jFwd 640 128 = true := by decide +kernel
theorem jFwd_1152 : checkFinRange jFwd 1152 128 = true := by decide +kernel
theorem jFwd_1664 : checkFinRange jFwd 1664 128 = true := by decide +kernel
theorem jFwd_2176 : checkFinRange jFwd 2176 128 = true := by decide +kernel
theorem jRev_128 : checkFinRange jRev 128 128 = true := by decide +kernel
theorem jRev_640 : checkFinRange jRev 640 128 = true := by decide +kernel
theorem jRev_1152 : checkFinRange jRev 1152 128 = true := by decide +kernel
theorem jRev_1664 : checkFinRange jRev 1664 128 = true := by decide +kernel
theorem jRev_2176 : checkFinRange jRev 2176 128 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
