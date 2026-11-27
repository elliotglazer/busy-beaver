module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases96part0 : List Case := [
⟨304, false, 3554822912, 333597440, 62, 0, 0⟩,
  ⟨308, false, 30935239424, 870468352, 68, 0, 0⟩,
  ⟨313, false, 127572003584, 24492788480, 72, 0, 0⟩,
  ⟨314, false, 15902853888, 870468352, 64, 0, 0⟩,
  ⟨317, false, 8386661120, 1944210176, 66, 0, 0⟩,
  ⟨321, false, 3957476096, 199379712, 60, 0, 0⟩]
private theorem cases96part0_good : cases96part0.all verified = true := by decide +kernel
private def cases96part6 : List Case := [
  ⟨324, false, 2078427904, 467815168, 58, 0, 0⟩,
  ⟨328, true, 11406560000, 1742883584, 32, 30, 37⟩,
  ⟨331, false, 32881396480, 7111592704, 70, 0, 0⟩,
  ⟨332, false, 1742883584, 132270848, 62, 0, 0⟩,
  ⟨335, false, 2011319040, 400706304, 62, 0, 0⟩,
  ⟨339, false, 7782681344, 266488576, 64, 0, 0⟩]
private theorem cases96part6_good : cases96part6.all verified = true := by decide +kernel
private def cases96part12 : List Case := [
  ⟨344, false, 31941872384, 6172068608, 68, 0, 0⟩,
  ⟨345, false, 4024584960, 266488576, 60, 0, 0⟩,
  ⟨349, false, 4293020416, 534924032, 62, 0, 0⟩,
  ⟨353, true, 705841920, 101862144, 30, 26, 33⟩,
  ⟨356, false, 2048019200, 437406464, 64, 0, 0⟩,
  ⟨357, false, 101862144, 1198848, 56, 0, 0⟩]
private theorem cases96part12_good : cases96part12.all verified = true := by decide +kernel
private def cases96part18 : List Case := [
  ⟨360, false, 118639360, 17976064, 56, 0, 0⟩,
  ⟨364, false, 479349504, 9587456, 58, 0, 0⟩,
  ⟨369, false, 1989298944, 378686208, 62, 0, 0⟩,
  ⟨370, false, 244468480, 9587456, 54, 0, 0⟩,
  ⟨374, false, 261245696, 26364672, 56, 0, 0⟩,
  ⟨378, true, 710036224, 106056448, 30, 26, 33⟩]
private theorem cases96part18_good : cases96part18.all verified = true := by decide +kernel
private def cases96part24 : List Case := [
  ⟨381, false, 2052213504, 441600768, 64, 0, 0⟩,
  ⟨382, false, 106056448, 5393152, 56, 0, 0⟩,
  ⟨385, false, 122833664, 22170368, 56, 0, 0⟩,
  ⟨389, false, 483543808, 13781760, 58, 0, 0⟩,
  ⟨394, false, 1993493248, 382880512, 62, 0, 0⟩,
  ⟨395, false, 248662784, 13781760, 54, 0, 0⟩]
private theorem cases96part24_good : cases96part24.all verified = true := by decide +kernel
private def cases96part30 : List Case := [
  ⟨399, false, 265440000, 30558976, 56, 0, 0⟩,
  ⟨402, false, 204622592, 3296000, 54, 0, 0⟩,
  ⟨405, false, 439503616, 36850432, 58, 0, 0⟩,
  ⟨409, false, 3862055680, 103959296, 64, 0, 0⟩,
  ⟨414, false, 15941651200, 3056749312, 68, 0, 0⟩,
  ⟨415, false, 1983007488, 103959296, 60, 0, 0⟩]
private theorem cases96part30_good : cases96part30.all verified = true := by decide +kernel
private def cases96part36 : List Case := [
  ⟨418, false, 1043483392, 238177024, 62, 0, 0⟩,
  ⟨422, false, 489835264, 20073216, 56, 0, 0⟩,
  ⟨425, false, 254954240, 53627648, 60, 0, 0⟩,
  ⟨428, false, 816990976, 11684608, 58, 0, 0⟩,
  ⟨431, false, 1756515072, 145902336, 62, 0, 0⟩,
  ⟨435, false, 15446723328, 414337792, 68, 0, 0⟩]
private theorem cases96part36_good : cases96part36.all verified = true := by decide +kernel
private def cases96part42 : List Case := [
  ⟨440, false, 63765105408, 12225497856, 72, 0, 0⟩,
  ⟨441, false, 7930530560, 414337792, 64, 0, 0⟩,
  ⟨444, false, 4172434176, 951208704, 66, 0, 0⟩,
  ⟨448, false, 1018317568, 78793472, 58, 0, 0⟩,
  ⟨451, false, 246565632, 45239040, 54, 0, 0⟩,
  ⟨455, true, 5665606400, 833768192, 31, 29, 36⟩]
private theorem cases96part42_good : cases96part42.all verified = true := by decide +kernel
theorem B199PureControlCases96 : controlCasesPart96.all verified = true := by
  change (cases96part0 ++ cases96part6 ++ cases96part12 ++ cases96part18 ++ cases96part24 ++ cases96part30 ++ cases96part36 ++ cases96part42).all verified = true
  simp only [List.all_append, cases96part0_good, cases96part6_good, cases96part12_good, cases96part18_good, cases96part24_good, cases96part30_good, cases96part36_good, cases96part42_good, Bool.and_true]
end P199.Control
