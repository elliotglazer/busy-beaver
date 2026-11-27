module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases864part0 : List Case := [
⟨2807, false, 7027182336, 584731392, 66, 0, 0⟩,
  ⟨2811, false, 61788015360, 1658473216, 72, 0, 0⟩,
  ⟨2816, false, 255061543680, 48903113472, 76, 0, 0⟩,
  ⟨2817, false, 31723244288, 1658473216, 68, 0, 0⟩,
  ⟨2820, false, 16690858752, 3805956864, 70, 0, 0⟩,
  ⟨2824, false, 7832488704, 316295936, 64, 0, 0⟩]
private theorem cases864part0_good : cases864part0.all verified = true := by decide +kernel
private def cases864part6 : List Case := [
  ⟨2827, false, 4074392320, 853166848, 68, 0, 0⟩,
  ⟨2830, false, 13066980096, 182078208, 66, 0, 0⟩,
  ⟨2833, false, 28099365632, 2329561856, 70, 0, 0⟩,
  ⟨2837, false, 247142697728, 6624529152, 76, 0, 0⟩,
  ⟨2842, false, 1020236811008, 195603090176, 80, 0, 0⟩,
  ⟨2843, false, 126883613440, 6624529152, 72, 0, 0⟩]
private theorem cases864part6_good : cases864part6.all verified = true := by decide +kernel
private def cases864part12 : List Case := [
  ⟨2846, false, 66754071296, 15214463744, 74, 0, 0⟩,
  ⟨2850, false, 16288205568, 1255820032, 66, 0, 0⟩,
  ⟨2853, false, 3940174592, 718949120, 62, 0, 0⟩,
  ⟨2857, true, 90644826880, 13335415552, 35, 33, 40⟩,
  ⟨2860, false, 262443518720, 56285088512, 76, 0, 0⟩,
  ⟨2861, false, 13335415552, 450513664, 68, 0, 0⟩]
private theorem cases864part12_good : cases864part12.all verified = true := by decide +kernel
private def cases864part18 : List Case := [
  ⟨2864, false, 15482899200, 2597997312, 68, 0, 0⟩,
  ⟨2868, false, 61653797632, 1524255488, 70, 0, 0⟩,
  ⟨2873, false, 254927325952, 48768895744, 74, 0, 0⟩,
  ⟨2874, false, 31589026560, 1524255488, 66, 0, 0⟩,
  ⟨2878, false, 33736510208, 3671739136, 68, 0, 0⟩,
  ⟨2884, true, 45346343680, 6691638016, 34, 32, 39⟩]
private theorem cases864part18_good : cases864part18.all verified = true := by decide +kernel
private def cases864part24 : List Case := [
  ⟨2887, false, 131245689600, 28166474496, 74, 0, 0⟩,
  ⟨2888, false, 6691638016, 249187072, 66, 0, 0⟩,
  ⟨2891, false, 7765379840, 1322928896, 66, 0, 0⟩,
  ⟨2895, false, 30850829056, 786057984, 68, 0, 0⟩,
  ⟨2900, false, 127487593216, 24408378112, 72, 0, 0⟩,
  ⟨2901, false, 15818443520, 786057984, 64, 0, 0⟩]
private theorem cases864part24_good : cases864part24.all verified = true := by decide +kernel
private def cases864part30 : List Case := [
  ⟨2905, false, 16892185344, 1859799808, 66, 0, 0⟩,
  ⟨2910, true, 11305372416, 1641696000, 32, 30, 37⟩,
  ⟨2913, false, 32780208896, 7010405120, 70, 0, 0⟩,
  ⟨2914, false, 1641696000, 31083264, 62, 0, 0⟩,
  ⟨2917, false, 1910131456, 299518720, 62, 0, 0⟩,
  ⟨2921, false, 7681493760, 165300992, 64, 0, 0⟩]
private theorem cases864part30_good : cases864part30.all verified = true := by decide +kernel
private def cases864part36 : List Case := [
  ⟨2926, false, 31840684800, 6070881024, 68, 0, 0⟩,
  ⟨2927, false, 3923397376, 165300992, 60, 0, 0⟩,
  ⟨2931, false, 4191832832, 433736448, 62, 0, 0⟩,
  ⟨2935, false, 3285863168, 64637696, 64, 0, 0⟩,
  ⟨2938, false, 7043959552, 601508608, 68, 0, 0⟩,
  ⟨2942, false, 61804792576, 1675250432, 74, 0, 0⟩]
private theorem cases864part36_good : cases864part36.all verified = true := by decide +kernel
private def cases864part42 : List Case := [
  ⟨2947, false, 255078320896, 48919890688, 78, 0, 0⟩,
  ⟨2948, false, 31740021504, 1675250432, 70, 0, 0⟩,
  ⟨2951, false, 16707635968, 3822734080, 72, 0, 0⟩,
  ⟨2955, false, 7849265920, 333073152, 66, 0, 0⟩,
  ⟨2958, false, 4091169536, 869944064, 70, 0, 0⟩,
  ⟨2961, false, 13083757312, 198855424, 68, 0, 0⟩]
private theorem cases864part42_good : cases864part42.all verified = true := by decide +kernel
theorem B199PureControlCases864 : controlCasesPart864.all verified = true := by
  change (cases864part0 ++ cases864part6 ++ cases864part12 ++ cases864part18 ++ cases864part24 ++ cases864part30 ++ cases864part36 ++ cases864part42).all verified = true
  simp only [List.all_append, cases864part0_good, cases864part6_good, cases864part12_good, cases864part18_good, cases864part24_good, cases864part30_good, cases864part36_good, cases864part42_good, Bool.and_true]
end P199.Control
