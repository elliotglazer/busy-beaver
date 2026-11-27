module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases672part0 : List Case := [
⟨2182, false, 130496866175744, 24943749909248, 92, 0, 0⟩,
  ⟨2183, false, 16147656887040, 754494098176, 84, 0, 0⟩,
  ⟨2187, false, 17247168514816, 1854005725952, 86, 0, 0⟩,
  ⟨2192, true, 23225762990848, 3434553690880, 43, 41, 48⟩,
  ⟨2195, false, 67206228101888, 14429669968640, 92, 0, 0⟩,
  ⟨2196, false, 3434553690880, 136018807552, 84, 0, 0⟩]
private theorem cases672part0_good : cases672part0.all verified = true := by decide +kernel
private def cases672part6 : List Case := [
  ⟨2199, false, 3984309504768, 685774621440, 84, 0, 0⟩,
  ⟨2203, false, 15804059503360, 410896714496, 86, 0, 0⟩,
  ⟨2208, false, 65282082753280, 12505524620032, 90, 0, 0⟩,
  ⟨2209, false, 8107478108928, 410896714496, 82, 0, 0⟩,
  ⟨2213, false, 8657233922816, 960652528384, 84, 0, 0⟩,
  ⟨2217, false, 104880294656, 1801079552, 72, 0, 0⟩]
private theorem cases672part6_good : cases672part6.all verified = true := by decide +kernel
private def cases672part12 : List Case := [
  ⟨2220, false, 225139378944, 18980948736, 76, 0, 0⟩,
  ⟨2224, false, 1977486035712, 53340687104, 82, 0, 0⟩,
  ⟨2229, false, 8162238941952, 1565169175296, 86, 0, 0⟩,
  ⟨2230, false, 1015413361408, 53340687104, 78, 0, 0⟩,
  ⟨2233, false, 534377024256, 122060163840, 80, 0, 0⟩,
  ⟨2237, true, 2896609037056, 422707874560, 40, 38, 45⟩]
private theorem cases672part12_good : cases672part12.all verified = true := by decide +kernel
private def cases672part18 : List Case := [
  ⟨2240, false, 8394167175936, 1797097409280, 86, 0, 0⟩,
  ⟨2241, false, 422707874560, 10391014144, 78, 0, 0⟩,
  ⟨2244, false, 491427351296, 79110490880, 78, 0, 0⟩,
  ⟨2248, false, 1968896101120, 44750752512, 80, 0, 0⟩,
  ⟨2253, false, 8153649007360, 1556579240704, 84, 0, 0⟩,
  ⟨2254, false, 1006823426816, 44750752512, 76, 0, 0⟩]
private theorem cases672part18_good : cases672part18.all verified = true := by decide +kernel
private def cases672part24 : List Case := [
  ⟨2258, false, 1075542903552, 113470229248, 78, 0, 0⟩,
  ⟨2262, false, 418412907264, 6096046848, 74, 0, 0⟩,
  ⟨2265, false, 899449244416, 74815523584, 78, 0, 0⟩,
  ⟨2269, false, 7908835871488, 212254477056, 84, 0, 0⟩,
  ⟨2274, false, 32647847496448, 6259568429824, 88, 0, 0⟩,
  ⟨2275, false, 4060545174272, 212254477056, 80, 0, 0⟩]
private theorem cases672part24_good : cases672part24.all verified = true := by decide +kernel
private def cases672part30 : List Case := [
  ⟨2278, false, 2136399825664, 487132384000, 82, 0, 0⟩,
  ⟨2284, false, 839319702272, 14685981440, 78, 0, 0⟩,
  ⟨2287, false, 1801392376576, 152124934912, 82, 0, 0⟩,
  ⟨2291, false, 15820165630720, 427002841856, 88, 0, 0⟩,
  ⟨2296, false, 65298188880640, 12521630747392, 92, 0, 0⟩,
  ⟨2297, false, 8123584236288, 427002841856, 84, 0, 0⟩]
private theorem cases672part30_good : cases672part30.all verified = true := by decide +kernel
private def cases672part36 : List Case := [
  ⟨2300, false, 4275293539072, 976758655744, 86, 0, 0⟩,
  ⟨2304, false, 2007550806784, 83405458176, 80, 0, 0⟩,
  ⟨2307, false, 1045478132480, 220844411648, 84, 0, 0⟩,
  ⟨2311, true, 11593917811456, 1698313161472, 42, 40, 47⟩,
  ⟨2314, false, 33584150366976, 7195871300352, 90, 0, 0⟩,
  ⟨2315, false, 1698313161472, 49045719808, 82, 0, 0⟩]
private theorem cases672part36_good : cases672part36.all verified = true := by decide +kernel
private def cases672part42 : List Case := [
  ⟨2318, false, 1973191068416, 323923626752, 82, 0, 0⟩,
  ⟨2322, false, 7883066067712, 186484673280, 84, 0, 0⟩,
  ⟨2327, false, 32622077692672, 6233798626048, 88, 0, 0⟩,
  ⟨2328, false, 4034775370496, 186484673280, 80, 0, 0⟩,
  ⟨2332, false, 4309653277440, 461362580224, 82, 0, 0⟩,
  ⟨2337, true, 5804301896448, 856499571456, 41, 39, 46⟩]
private theorem cases672part42_good : cases672part42.all verified = true := by decide +kernel
theorem B199PureControlCases672 : controlCasesPart672.all verified = true := by
  change (cases672part0 ++ cases672part6 ++ cases672part12 ++ cases672part18 ++ cases672part24 ++ cases672part30 ++ cases672part36 ++ cases672part42).all verified = true
  simp only [List.all_append, cases672part0_good, cases672part6_good, cases672part12_good, cases672part18_good, cases672part24_good, cases672part30_good, cases672part36_good, cases672part42_good, Bool.and_true]
end P199.Control
