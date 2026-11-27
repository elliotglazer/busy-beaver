module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases624part0 : List Case := [
⟨2022, false, 2150213827054336, 461363966790400, 102, 0, 0⟩,
  ⟨2023, false, 109520245902080, 3967129635584, 94, 0, 0⟩,
  ⟨2026, false, 127112431946496, 21559315680000, 94, 0, 0⟩,
  ⟨2030, false, 505344431901440, 12763222657792, 96, 0, 0⟩,
  ⟨2035, false, 2088641175898880, 399791315634944, 100, 0, 0⟩,
  ⟨2036, false, 259053827279616, 12763222657792, 92, 0, 0⟩]
private theorem cases624part0_good : cases624part0.all verified = true := by decide +kernel
private def cases624part6 : List Case := [
  ⟨2040, false, 276646013324032, 30355408702208, 94, 0, 0⟩,
  ⟨2045, true, 185111670311680, 26781995911936, 46, 44, 51⟩,
  ⟨2048, false, 536955391200000, 114742926134016, 98, 0, 0⟩,
  ⟨2049, false, 26781995911936, 393716845312, 90, 0, 0⟩,
  ⟨2052, false, 31180042423040, 4791763356416, 90, 0, 0⟩,
  ⟨2056, false, 125738042411776, 2592740100864, 92, 0, 0⟩]
private theorem cases624part6_good : cases624part6.all verified = true := by decide +kernel
private def cases624part12 : List Case := [
  ⟨2061, false, 521562228411136, 99349763345152, 96, 0, 0⟩,
  ⟨2062, false, 64165391256320, 2592740100864, 88, 0, 0⟩,
  ⟨2066, false, 68563437767424, 6990786611968, 90, 0, 0⟩,
  ⟨2071, true, 93302449392384, 14137612192512, 45, 43, 50⟩,
  ⟨2074, false, 269224309836544, 58118077303552, 96, 0, 0⟩,
  ⟨2075, false, 14137612192512, 943472659200, 88, 0, 0⟩]
private theorem cases624part12_good : cases624part12.all verified = true := by decide +kernel
private def cases624part18 : List Case := [
  ⟨2078, false, 16336635448064, 3142495914752, 88, 0, 0⟩,
  ⟨2082, false, 63615635442432, 2042984286976, 90, 0, 0⟩,
  ⟨2087, false, 261527728442112, 50421495909120, 94, 0, 0⟩,
  ⟨2088, false, 32829309864704, 2042984286976, 86, 0, 0⟩,
  ⟨2092, false, 35028333120256, 4242007542528, 88, 0, 0⟩,
  ⟨2095, false, 6853347658496, 256277891840, 82, 0, 0⟩]
private theorem cases624part18_good : cases624part18.all verified = true := by decide +kernel
private def cases624part24 : List Case := [
  ⟨2098, false, 14549929052928, 1355789519616, 86, 0, 0⟩,
  ⟨2102, false, 126700115086080, 3554812775168, 92, 0, 0⟩,
  ⟨2107, false, 522524301085440, 100311836019456, 96, 0, 0⟩,
  ⟨2108, false, 65127463930624, 3554812775168, 88, 0, 0⟩,
  ⟨2111, false, 34341138352896, 7952859286272, 90, 0, 0⟩,
  ⟨2117, false, 1682207034112, 32939592448, 78, 0, 0⟩]
private theorem cases624part24_good : cases624part24.all verified = true := by decide +kernel
private def cases624part30 : List Case := [
  ⟨2120, false, 3606352382720, 307817499392, 82, 0, 0⟩,
  ⟨2124, false, 31643898891008, 857573313280, 88, 0, 0⟩,
  ⟨2129, false, 130599945390848, 25046829124352, 92, 0, 0⟩,
  ⟨2130, false, 16250736102144, 857573313280, 84, 0, 0⟩,
  ⟨2133, false, 8554154707712, 1957084941056, 86, 0, 0⟩,
  ⟨2139, false, 3365834214144, 67299330816, 82, 0, 0⟩]
private theorem cases624part30_good : cases624part30.all verified = true := by decide +kernel
private def cases624part36 : List Case := [
  ⟨2142, false, 7214124911360, 617055144704, 86, 0, 0⟩,
  ⟨2146, false, 63289217927936, 1716566772480, 92, 0, 0⟩,
  ⟨2151, false, 261201310927616, 50095078394624, 96, 0, 0⟩,
  ⟨2152, false, 32502892350208, 1716566772480, 88, 0, 0⟩,
  ⟨2155, false, 17109729561344, 3915590028032, 90, 0, 0⟩,
  ⟨2159, false, 8038758632192, 342177237760, 84, 0, 0⟩]
private theorem cases624part36_good : cases624part36.all verified = true := by decide +kernel
private def cases624part42 : List Case := [
  ⟨2162, false, 4190467934976, 891933051648, 88, 0, 0⟩,
  ⟨2166, true, 46384226650880, 6801808050944, 44, 42, 49⟩,
  ⟨2169, false, 134345156872960, 28792040606464, 94, 0, 0⟩,
  ⟨2170, false, 6801808050944, 204738284288, 86, 0, 0⟩,
  ⟨2173, false, 7901319678720, 1304249912064, 86, 0, 0⟩,
  ⟨2177, false, 31540819675904, 754494098176, 88, 0, 0⟩]
private theorem cases624part42_good : cases624part42.all verified = true := by decide +kernel
theorem B199PureControlCases624 : controlCasesPart624.all verified = true := by
  change (cases624part0 ++ cases624part6 ++ cases624part12 ++ cases624part18 ++ cases624part24 ++ cases624part30 ++ cases624part36 ++ cases624part42).all verified = true
  simp only [List.all_append, cases624part0_good, cases624part6_good, cases624part12_good, cases624part18_good, cases624part24_good, cases624part30_good, cases624part36_good, cases624part42_good, Bool.and_true]
end P199.Control
