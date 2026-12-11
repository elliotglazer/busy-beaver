module
public import JRel0
public import JRel1
public import JRel2
public import JRel3
@[expose] public section
namespace ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm ZfcIndependentTm.Bootloader
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jFwd_all (p : Fin 2494) : jFwd p = true := by
  have h : p.val < 2494 := p.isLt
  by_cases h0 : p.val < 128
  · exact checkFinRange_sound jFwd_0 p (by omega) (by omega)
  by_cases h128 : p.val < 256
  · exact checkFinRange_sound jFwd_128 p (by omega) (by omega)
  by_cases h256 : p.val < 384
  · exact checkFinRange_sound jFwd_256 p (by omega) (by omega)
  by_cases h384 : p.val < 512
  · exact checkFinRange_sound jFwd_384 p (by omega) (by omega)
  by_cases h512 : p.val < 640
  · exact checkFinRange_sound jFwd_512 p (by omega) (by omega)
  by_cases h640 : p.val < 768
  · exact checkFinRange_sound jFwd_640 p (by omega) (by omega)
  by_cases h768 : p.val < 896
  · exact checkFinRange_sound jFwd_768 p (by omega) (by omega)
  by_cases h896 : p.val < 1024
  · exact checkFinRange_sound jFwd_896 p (by omega) (by omega)
  by_cases h1024 : p.val < 1152
  · exact checkFinRange_sound jFwd_1024 p (by omega) (by omega)
  by_cases h1152 : p.val < 1280
  · exact checkFinRange_sound jFwd_1152 p (by omega) (by omega)
  by_cases h1280 : p.val < 1408
  · exact checkFinRange_sound jFwd_1280 p (by omega) (by omega)
  by_cases h1408 : p.val < 1536
  · exact checkFinRange_sound jFwd_1408 p (by omega) (by omega)
  by_cases h1536 : p.val < 1664
  · exact checkFinRange_sound jFwd_1536 p (by omega) (by omega)
  by_cases h1664 : p.val < 1792
  · exact checkFinRange_sound jFwd_1664 p (by omega) (by omega)
  by_cases h1792 : p.val < 1920
  · exact checkFinRange_sound jFwd_1792 p (by omega) (by omega)
  by_cases h1920 : p.val < 2048
  · exact checkFinRange_sound jFwd_1920 p (by omega) (by omega)
  by_cases h2048 : p.val < 2176
  · exact checkFinRange_sound jFwd_2048 p (by omega) (by omega)
  by_cases h2176 : p.val < 2304
  · exact checkFinRange_sound jFwd_2176 p (by omega) (by omega)
  by_cases h2304 : p.val < 2432
  · exact checkFinRange_sound jFwd_2304 p (by omega) (by omega)
  exact checkFinRange_sound jFwd_2432 p (by omega) (by omega)
theorem jRev_all (p : Fin 2496) : jRev p = true := by
  have h : p.val < 2496 := p.isLt
  by_cases h0 : p.val < 128
  · exact checkFinRange_sound jRev_0 p (by omega) (by omega)
  by_cases h128 : p.val < 256
  · exact checkFinRange_sound jRev_128 p (by omega) (by omega)
  by_cases h256 : p.val < 384
  · exact checkFinRange_sound jRev_256 p (by omega) (by omega)
  by_cases h384 : p.val < 512
  · exact checkFinRange_sound jRev_384 p (by omega) (by omega)
  by_cases h512 : p.val < 640
  · exact checkFinRange_sound jRev_512 p (by omega) (by omega)
  by_cases h640 : p.val < 768
  · exact checkFinRange_sound jRev_640 p (by omega) (by omega)
  by_cases h768 : p.val < 896
  · exact checkFinRange_sound jRev_768 p (by omega) (by omega)
  by_cases h896 : p.val < 1024
  · exact checkFinRange_sound jRev_896 p (by omega) (by omega)
  by_cases h1024 : p.val < 1152
  · exact checkFinRange_sound jRev_1024 p (by omega) (by omega)
  by_cases h1152 : p.val < 1280
  · exact checkFinRange_sound jRev_1152 p (by omega) (by omega)
  by_cases h1280 : p.val < 1408
  · exact checkFinRange_sound jRev_1280 p (by omega) (by omega)
  by_cases h1408 : p.val < 1536
  · exact checkFinRange_sound jRev_1408 p (by omega) (by omega)
  by_cases h1536 : p.val < 1664
  · exact checkFinRange_sound jRev_1536 p (by omega) (by omega)
  by_cases h1664 : p.val < 1792
  · exact checkFinRange_sound jRev_1664 p (by omega) (by omega)
  by_cases h1792 : p.val < 1920
  · exact checkFinRange_sound jRev_1792 p (by omega) (by omega)
  by_cases h1920 : p.val < 2048
  · exact checkFinRange_sound jRev_1920 p (by omega) (by omega)
  by_cases h2048 : p.val < 2176
  · exact checkFinRange_sound jRev_2048 p (by omega) (by omega)
  by_cases h2176 : p.val < 2304
  · exact checkFinRange_sound jRev_2176 p (by omega) (by omega)
  by_cases h2304 : p.val < 2432
  · exact checkFinRange_sound jRev_2304 p (by omega) (by omega)
  exact checkFinRange_sound jRev_2432 p (by omega) (by omega)

end ZfcIndependentTm.VMCorrectness
