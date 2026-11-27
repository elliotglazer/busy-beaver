module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases912part0 : List Case := [
⟨2964, false, 28116142848, 2346339072, 72, 0, 0⟩,
  ⟨2968, false, 247159474944, 6641306368, 78, 0, 0⟩,
  ⟨2973, false, 1020253588224, 195619867392, 82, 0, 0⟩,
  ⟨2974, false, 126900390656, 6641306368, 74, 0, 0⟩,
  ⟨2977, false, 66770848512, 15231240960, 76, 0, 0⟩,
  ⟨2981, false, 16304982784, 1272597248, 68, 0, 0⟩]
private theorem cases912part0_good : cases912part0.all verified = true := by decide +kernel
private def cases912part6 : List Case := [
  ⟨2984, false, 3956951808, 735726336, 64, 0, 0⟩,
  ⟨2988, true, 90661604096, 13352192768, 37, 33, 40⟩,
  ⟨2991, false, 262460295936, 56301865728, 78, 0, 0⟩,
  ⟨2992, false, 13352192768, 467290880, 70, 0, 0⟩,
  ⟨2995, false, 15499676416, 2614774528, 70, 0, 0⟩,
  ⟨2999, false, 61670574848, 1541032704, 72, 0, 0⟩]
private theorem cases912part6_good : cases912part6.all verified = true := by decide +kernel
private def cases912part12 : List Case := [
  ⟨3004, false, 254944103168, 48785672960, 76, 0, 0⟩,
  ⟨3005, false, 31605803776, 1541032704, 68, 0, 0⟩,
  ⟨3009, false, 33753287424, 3688516352, 70, 0, 0⟩,
  ⟨3014, true, 11406035712, 1742359296, 32, 30, 37⟩,
  ⟨3017, false, 32880872192, 7111068416, 70, 0, 0⟩,
  ⟨3018, false, 1742359296, 131746560, 62, 0, 0⟩]
private theorem cases912part12_good : cases912part12.all verified = true := by decide +kernel
private def cases912part18 : List Case := [
  ⟨3021, false, 2010794752, 400182016, 62, 0, 0⟩,
  ⟨3025, false, 7782157056, 265964288, 64, 0, 0⟩,
  ⟨3030, false, 31941348096, 6171544320, 68, 0, 0⟩,
  ⟨3031, false, 4024060672, 265964288, 60, 0, 0⟩,
  ⟨3035, false, 4292496128, 534399744, 62, 0, 0⟩,
  ⟨3038, false, 104483584, 3820288, 52, 0, 0⟩]
private theorem cases912part18_good : cases912part18.all verified = true := by decide +kernel
private def cases912part24 : List Case := [
  ⟨3041, false, 221924096, 20597504, 56, 0, 0⟩,
  ⟨3045, false, 1933200128, 54151936, 62, 0, 0⟩,
  ⟨3050, false, 7972997888, 1530546944, 66, 0, 0⟩,
  ⟨3051, false, 993676032, 54151936, 58, 0, 0⟩,
  ⟨3054, false, 523913984, 121260800, 60, 0, 0⟩,
  ⟨3058, false, 247089920, 12208896, 54, 0, 0⟩]
private theorem cases912part24_good : cases912part24.all verified = true := by decide +kernel
private def cases912part30 : List Case := [
  ⟨3061, false, 129649408, 28986112, 52, 0, 0⟩,
  ⟨3064, false, 410667776, 8014592, 56, 0, 0⟩,
  ⟨3067, false, 880429824, 75123456, 60, 0, 0⟩,
  ⟨3071, false, 7725533952, 209341184, 66, 0, 0⟩,
  ⟨3076, false, 31884724992, 6114921216, 70, 0, 0⟩,
  ⟨3077, false, 3967437568, 209341184, 62, 0, 0⟩]
private theorem cases912part30_good : cases912part30.all verified = true := by decide +kernel
private def cases912part36 : List Case := [
  ⟨3080, false, 2088389376, 477776640, 64, 0, 0⟩,
  ⟨3084, false, 511331072, 41569024, 56, 0, 0⟩,
  ⟨3087, false, 125455104, 24791808, 52, 0, 0⟩,
  ⟨3091, true, 2834975488, 419056384, 30, 28, 35⟩,
  ⟨3094, false, 8203684608, 1761233664, 66, 0, 0⟩,
  ⟨3095, false, 419056384, 16403200, 58, 0, 0⟩]
private theorem cases912part36_good : cases912part36.all verified = true := by decide +kernel
private def cases912part42 : List Case := [
  ⟨3098, false, 486165248, 83512064, 58, 0, 0⟩,
  ⟨3102, false, 1929005824, 49957632, 60, 0, 0⟩,
  ⟨3107, false, 7968803584, 1526352640, 64, 0, 0⟩,
  ⟨3108, false, 989481728, 49957632, 56, 0, 0⟩,
  ⟨3112, false, 1056590592, 117066496, 58, 0, 0⟩,
  ⟨3116, false, 25578240, 412416, 46, 0, 0⟩]
private theorem cases912part42_good : cases912part42.all verified = true := by decide +kernel
theorem B199PureControlCases912 : controlCasesPart912.all verified = true := by
  change (cases912part0 ++ cases912part6 ++ cases912part12 ++ cases912part18 ++ cases912part24 ++ cases912part30 ++ cases912part36 ++ cases912part42).all verified = true
  simp only [List.all_append, cases912part0_good, cases912part6_good, cases912part12_good, cases912part18_good, cases912part24_good, cases912part30_good, cases912part36_good, cases912part42_good, Bool.and_true]
end P199.Control
