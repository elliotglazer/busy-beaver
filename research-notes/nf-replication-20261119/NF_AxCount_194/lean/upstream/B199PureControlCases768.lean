module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases768part0 : List Case := [
⟨2496, false, 16801565657856, 3607426124544, 88, 0, 0⟩,
  ⟨2497, false, 858647055104, 34013334272, 80, 0, 0⟩,
  ⟨2500, false, 996086008576, 171452287744, 80, 0, 0⟩,
  ⟨2504, false, 3951023508224, 102732811008, 82, 0, 0⟩,
  ⟨2509, false, 16320529320704, 3126389787392, 86, 0, 0⟩,
  ⟨2510, false, 2026878159616, 102732811008, 78, 0, 0⟩]
private theorem cases768part0_good : cases768part0.all verified = true := by decide +kernel
private def cases768part6 : List Case := [
  ⟨2514, false, 2164317113088, 240171764480, 80, 0, 0⟩,
  ⟨2518, false, 26228706048, 458902272, 68, 0, 0⟩,
  ⟨2521, false, 56293477120, 4753869568, 72, 0, 0⟩,
  ⟨2525, false, 494380141312, 13343804160, 78, 0, 0⟩,
  ⟨2530, false, 2040568367872, 391300926208, 82, 0, 0⟩,
  ⟨2531, false, 253861972736, 13343804160, 74, 0, 0⟩]
private theorem cases768part6_good : cases768part6.all verified = true := by decide +kernel
private def cases768part12 : List Case := [
  ⟨2534, false, 133602888448, 30523673344, 76, 0, 0⟩,
  ⟨2538, false, 62735928064, 2606385920, 70, 0, 0⟩,
  ⟨2541, false, 32671156992, 6901353216, 74, 0, 0⟩,
  ⟨2544, false, 104611859200, 1532644096, 72, 0, 0⟩,
  ⟨2547, false, 224870943488, 18712513280, 76, 0, 0⟩,
  ⟨2551, false, 1977217600256, 53072251648, 82, 0, 0⟩]
private theorem cases768part12_good : cases768part12.all verified = true := by decide +kernel
private def cases768part18 : List Case := [
  ⟨2556, false, 8161970506496, 1564900739840, 86, 0, 0⟩,
  ⟨2557, false, 1015144925952, 53072251648, 78, 0, 0⟩,
  ⟨2560, false, 534108588800, 121791728384, 80, 0, 0⟩,
  ⟨2564, false, 130381662976, 10122578688, 72, 0, 0⟩,
  ⟨2567, false, 31597415168, 5827611392, 68, 0, 0⟩,
  ⟨2571, true, 725234633472, 106759342848, 38, 36, 43⟩]
private theorem cases768part18_good : cases768part18.all verified = true := by decide +kernel
private def cases768part24 : List Case := [
  ⟨2574, false, 2099624168192, 450356726528, 82, 0, 0⟩,
  ⟨2575, false, 106759342848, 3680127744, 74, 0, 0⟩,
  ⟨2578, false, 123939212032, 20859996928, 74, 0, 0⟩,
  ⟨2582, false, 493306399488, 12270062336, 76, 0, 0⟩,
  ⟨2587, false, 2039494626048, 390227184384, 80, 0, 0⟩,
  ⟨2588, false, 252788230912, 12270062336, 72, 0, 0⟩]
private theorem cases768part24_good : cases768part24.all verified = true := by decide +kernel
private def cases768part30 : List Case := [
  ⟨2592, false, 269968100096, 29449931520, 74, 0, 0⟩,
  ⟨2597, true, 361773026048, 52535380736, 37, 35, 42⟩,
  ⟨2600, false, 1048967793408, 224334072576, 80, 0, 0⟩,
  ⟨2601, false, 52535380736, 995773184, 72, 0, 0⟩,
  ⟨2604, false, 61125315328, 9585707776, 72, 0, 0⟩,
  ⟨2608, false, 245808909056, 5290740480, 74, 0, 0⟩]
private theorem cases768part30_good : cases768part30.all verified = true := by decide +kernel
private def cases768part36 : List Case := [
  ⟨2613, false, 1018903022336, 194269301504, 78, 0, 0⟩,
  ⟨2614, false, 125549824768, 5290740480, 70, 0, 0⟩,
  ⟨2618, false, 134139759360, 13880675072, 72, 0, 0⟩,
  ⟨2623, true, 182458141440, 27839318784, 36, 34, 41⟩,
  ⟨2626, false, 526055525120, 113738664704, 78, 0, 0⟩,
  ⟨2627, false, 27839318784, 2069515008, 70, 0, 0⟩]
private theorem cases768part36_good : cases768part36.all verified = true := by decide +kernel
private def cases768part42 : List Case := [
  ⟨2630, false, 32134286080, 6364482304, 70, 0, 0⟩,
  ⟨2634, false, 124476082944, 4216998656, 72, 0, 0⟩,
  ⟨2639, false, 511023139584, 98706279168, 76, 0, 0⟩,
  ⟨2640, false, 64346540800, 4216998656, 68, 0, 0⟩,
  ⟨2644, false, 68641508096, 8511965952, 70, 0, 0⟩,
  ⟨2647, false, 6565808896, 123357952, 66, 0, 0⟩]
private theorem cases768part42_good : cases768part42.all verified = true := by decide +kernel
theorem B199PureControlCases768 : controlCasesPart768.all verified = true := by
  change (cases768part0 ++ cases768part6 ++ cases768part12 ++ cases768part18 ++ cases768part24 ++ cases768part30 ++ cases768part36 ++ cases768part42).all verified = true
  simp only [List.all_append, cases768part0_good, cases768part6_good, cases768part12_good, cases768part18_good, cases768part24_good, cases768part30_good, cases768part36_good, cases768part42_good, Bool.and_true]
end P199.Control
