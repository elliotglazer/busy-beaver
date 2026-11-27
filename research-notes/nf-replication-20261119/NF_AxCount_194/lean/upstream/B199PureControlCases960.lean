module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases960part0 : List Case := [
⟨3119, false, 54938368, 4606720, 50, 0, 0⟩,
  ⟨3123, false, 482757376, 12995328, 56, 0, 0⟩,
  ⟨3128, false, 1992706816, 382094080, 60, 0, 0⟩,
  ⟨3129, false, 247876352, 12995328, 52, 0, 0⟩,
  ⟨3132, false, 130435840, 29772544, 54, 0, 0⟩,
  ⟨3136, false, 61229824, 2509568, 48, 0, 0⟩]
private theorem cases960part0_good : cases960part0.all verified = true := by decide +kernel
private def cases960part6 : List Case := [
  ⟨3139, false, 31869696, 6703872, 52, 0, 0⟩,
  ⟨3142, false, 51792640, 1460992, 50, 0, 0⟩,
  ⟨3145, false, 110512896, 9849600, 54, 0, 0⟩,
  ⟨3149, false, 966150912, 26626816, 60, 0, 0⟩,
  ⟨3154, false, 3986049792, 764824320, 64, 0, 0⟩,
  ⟨3155, false, 496388864, 26626816, 56, 0, 0⟩]
private theorem cases960part6_good : cases960part6.all verified = true := by decide +kernel
private def cases960part12 : List Case := [
  ⟨3158, false, 261507840, 60181248, 58, 0, 0⟩,
  ⟨3162, false, 123095808, 5655296, 52, 0, 0⟩,
  ⟨3165, false, 64375552, 14043904, 50, 0, 0⟩,
  ⟨3169, true, 708201216, 104221440, 28, 26, 33⟩,
  ⟨3172, false, 2050378496, 439765760, 62, 0, 0⟩,
  ⟨3173, false, 104221440, 3558144, 54, 0, 0⟩]
private theorem cases960part12_good : cases960part12.all verified = true := by decide +kernel
private def cases960part18 : List Case := [
  ⟨3176, false, 120998656, 20335360, 54, 0, 0⟩,
  ⟨3180, false, 481708800, 11946752, 56, 0, 0⟩,
  ⟨3185, false, 1991658240, 381045504, 60, 0, 0⟩,
  ⟨3186, false, 246827776, 11946752, 52, 0, 0⟩,
  ⟨3190, false, 263604992, 28723968, 54, 0, 0⟩,
  ⟨3194, false, 51268352, 936704, 50, 0, 0⟩]
private theorem cases960part18_good : cases960part18.all verified = true := by decide +kernel
private def cases960part24 : List Case := [
  ⟨3197, false, 109988608, 9325312, 54, 0, 0⟩,
  ⟨3201, false, 965626624, 26102528, 60, 0, 0⟩,
  ⟨3206, false, 3985525504, 764300032, 64, 0, 0⟩,
  ⟨3207, false, 495864576, 26102528, 56, 0, 0⟩,
  ⟨3210, false, 260983552, 59656960, 58, 0, 0⟩,
  ⟨3214, false, 122571520, 5131008, 52, 0, 0⟩]
private theorem cases960part24_good : cases960part24.all verified = true := by decide +kernel
private def cases960part30 : List Case := [
  ⟨3217, false, 63851264, 13519616, 56, 0, 0⟩,
  ⟨3220, false, 204360448, 3033856, 54, 0, 0⟩,
  ⟨3223, false, 439241472, 36588288, 58, 0, 0⟩,
  ⟨3227, false, 3861793536, 103697152, 64, 0, 0⟩,
  ⟨3232, false, 15941389056, 3056487168, 68, 0, 0⟩,
  ⟨3233, false, 1982745344, 103697152, 60, 0, 0⟩]
private theorem cases960part30_good : cases960part30.all verified = true := by decide +kernel
private def cases960part36 : List Case := [
  ⟨3236, false, 1043221248, 237914880, 62, 0, 0⟩,
  ⟨3240, false, 254692096, 19811072, 54, 0, 0⟩,
  ⟨3243, false, 61754112, 11422464, 50, 0, 0⟩,
  ⟨3247, true, 1416514304, 208554752, 29, 27, 34⟩,
  ⟨3250, false, 4100868864, 879643392, 64, 0, 0⟩,
  ⟨3251, false, 208554752, 7228160, 56, 0, 0⟩]
private theorem cases960part36_good : cases960part36.all verified = true := by decide +kernel
private def cases960part42 : List Case := [
  ⟨3254, false, 242109184, 40782592, 56, 0, 0⟩,
  ⟨3258, false, 963529472, 24005376, 58, 0, 0⟩,
  ⟨3263, false, 3983428352, 762202880, 62, 0, 0⟩,
  ⟨3264, false, 493767424, 24005376, 54, 0, 0⟩,
  ⟨3268, false, 527321856, 57559808, 56, 0, 0⟩,
  ⟨3273, true, 706628352, 102648576, 28, 26, 33⟩]
private theorem cases960part42_good : cases960part42.all verified = true := by decide +kernel
theorem B199PureControlCases960 : controlCasesPart960.all verified = true := by
  change (cases960part0 ++ cases960part6 ++ cases960part12 ++ cases960part18 ++ cases960part24 ++ cases960part30 ++ cases960part36 ++ cases960part42).all verified = true
  simp only [List.all_append, cases960part0_good, cases960part6_good, cases960part12_good, cases960part18_good, cases960part24_good, cases960part30_good, cases960part36_good, cases960part42_good, Bool.and_true]
end P199.Control
