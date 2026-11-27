module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases816part0 : List Case := [
⟨2650, false, 14082001664, 1197099776, 70, 0, 0⟩,
  ⟨2654, false, 123603667712, 3344583424, 76, 0, 0⟩,
  ⟨2659, false, 510150724352, 97833863936, 80, 0, 0⟩,
  ⟨2660, false, 63474125568, 3344583424, 72, 0, 0⟩,
  ⟨2663, false, 33409354496, 7639550720, 74, 0, 0⟩,
  ⟨2667, false, 8176421632, 660228864, 66, 0, 0⟩]
private theorem cases816part0_good : cases816part0.all verified = true := by decide +kernel
private def cases816part6 : List Case := [
  ⟨2670, false, 2002406144, 391793408, 62, 0, 0⟩,
  ⟨2673, false, 13142477568, 257575680, 66, 0, 0⟩,
  ⟨2676, false, 28174863104, 2405059328, 70, 0, 0⟩,
  ⟨2680, false, 247218195200, 6700026624, 76, 0, 0⟩,
  ⟨2685, false, 1020312308480, 195678587648, 80, 0, 0⟩,
  ⟨2686, false, 126959110912, 6700026624, 72, 0, 0⟩]
private theorem cases816part6_good : cases816part6.all verified = true := by decide +kernel
private def cases816part12 : List Case := [
  ⟨2689, false, 66829568768, 15289961216, 74, 0, 0⟩,
  ⟨2693, false, 31396088576, 1331317504, 68, 0, 0⟩,
  ⟨2696, false, 16363703040, 3478801152, 72, 0, 0⟩,
  ⟨2699, false, 52334054144, 794446592, 70, 0, 0⟩,
  ⟨2702, false, 112463596288, 9384381184, 74, 0, 0⟩,
  ⟨2706, false, 988636924672, 26564250368, 80, 0, 0⟩]
private theorem cases816part12_good : cases816part12.all verified = true := by decide +kernel
private def cases816part18 : List Case := [
  ⟨2711, false, 4081013377792, 782478494464, 84, 0, 0⟩,
  ⟨2712, false, 507600587520, 26564250368, 76, 0, 0⟩,
  ⟨2715, false, 267082418944, 60923988736, 78, 0, 0⟩,
  ⟨2719, false, 65218956032, 5089413888, 70, 0, 0⟩,
  ⟨2722, false, 15826832128, 2941930240, 66, 0, 0⟩,
  ⟨2726, true, 362645441280, 53407795968, 37, 35, 42⟩]
private theorem cases816part18_good : cases816part18.all verified = true := by decide +kernel
private def cases816part24 : List Case := [
  ⟨2729, false, 1049840208640, 225206487808, 80, 0, 0⟩,
  ⟨2730, false, 53407795968, 1868188416, 72, 0, 0⟩,
  ⟨2733, false, 61997730560, 10458123008, 72, 0, 0⟩,
  ⟨2737, false, 246681324288, 6163155712, 74, 0, 0⟩,
  ⟨2742, false, 1019775437568, 195141716736, 78, 0, 0⟩,
  ⟨2743, false, 126422240000, 6163155712, 70, 0, 0⟩]
private theorem cases816part24_good : cases816part24.all verified = true := by decide +kernel
private def cases816part30 : List Case := [
  ⟨2747, false, 135012174592, 14753090304, 72, 0, 0⟩,
  ⟨2753, true, 181451508480, 26832685824, 36, 34, 41⟩,
  ⟨2756, false, 525048892160, 112732031744, 78, 0, 0⟩,
  ⟨2757, false, 26832685824, 1062882048, 70, 0, 0⟩,
  ⟨2760, false, 31127653120, 5357849344, 70, 0, 0⟩,
  ⟨2764, false, 123469449984, 3210365696, 72, 0, 0⟩]
private theorem cases816part30_good : cases816part30.all verified = true := by decide +kernel
private def cases816part36 : List Case := [
  ⟨2769, false, 510016506624, 97699646208, 76, 0, 0⟩,
  ⟨2770, false, 63339907840, 3210365696, 68, 0, 0⟩,
  ⟨2774, false, 67634875136, 7505332992, 70, 0, 0⟩,
  ⟨2778, false, 819612416, 14306048, 60, 0, 0⟩,
  ⟨2781, false, 1759136512, 148523776, 64, 0, 0⟩,
  ⟨2785, false, 15449344768, 416959232, 70, 0, 0⟩]
private theorem cases816part36_good : cases816part36.all verified = true := by decide +kernel
private def cases816part42 : List Case := [
  ⟨2790, false, 63767726848, 12228119296, 74, 0, 0⟩,
  ⟨2791, false, 7933152000, 416959232, 66, 0, 0⟩,
  ⟨2794, false, 4175055616, 953830144, 68, 0, 0⟩,
  ⟨2798, false, 1960463104, 81414912, 62, 0, 0⟩,
  ⟨2801, false, 1020939008, 215632640, 66, 0, 0⟩,
  ⟨2804, false, 3269085952, 47860480, 62, 0, 0⟩]
private theorem cases816part42_good : cases816part42.all verified = true := by decide +kernel
theorem B199PureControlCases816 : controlCasesPart816.all verified = true := by
  change (cases816part0 ++ cases816part6 ++ cases816part12 ++ cases816part18 ++ cases816part24 ++ cases816part30 ++ cases816part36 ++ cases816part42).all verified = true
  simp only [List.all_append, cases816part0_good, cases816part6_good, cases816part12_good, cases816part18_good, cases816part24_good, cases816part30_good, cases816part36_good, cases816part42_good, Bool.and_true]
end P199.Control
