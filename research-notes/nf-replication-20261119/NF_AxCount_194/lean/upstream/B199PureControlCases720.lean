module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases720part0 : List Case := [
⟨2340, false, 16799418174208, 3605278640896, 88, 0, 0⟩,
  ⟨2341, false, 856499571456, 31865850624, 80, 0, 0⟩,
  ⟨2344, false, 993938524928, 169304804096, 80, 0, 0⟩,
  ⟨2348, false, 3948876024576, 100585327360, 82, 0, 0⟩,
  ⟨2353, false, 16318381837056, 3124242303744, 86, 0, 0⟩,
  ⟨2354, false, 2024730675968, 100585327360, 78, 0, 0⟩]
private theorem cases720part0_good : cases720part0.all verified = true := by decide +kernel
private def cases720part6 : List Case := [
  ⟨2358, false, 2162169629440, 238024280832, 80, 0, 0⟩,
  ⟨2362, false, 210106993408, 3948563200, 72, 0, 0⟩,
  ⟨2365, false, 450625161984, 38308301568, 76, 0, 0⟩,
  ⟨2369, false, 3955318475520, 107027778304, 82, 0, 0⟩,
  ⟨2374, false, 16324824288000, 3130684754688, 86, 0, 0⟩,
  ⟨2375, false, 2031173126912, 107027778304, 78, 0, 0⟩]
private theorem cases720part6_good : cases720part6.all verified = true := by decide +kernel
private def cases720part12 : List Case := [
  ⟨2378, false, 1069100452608, 244466731776, 80, 0, 0⟩,
  ⟨2382, false, 502164769536, 21128432384, 74, 0, 0⟩,
  ⟨2385, false, 261646600960, 55488170752, 78, 0, 0⟩,
  ⟨2388, false, 424855358208, 12538497792, 76, 0, 0⟩,
  ⟨2391, false, 905891695360, 81257974528, 80, 0, 0⟩,
  ⟨2395, false, 7915278322432, 218696928000, 86, 0, 0⟩]
private theorem cases720part12_good : cases720part12.all verified = true := by decide +kernel
private def cases720part18 : List Case := [
  ⟨2400, false, 32654289947392, 6266010880768, 90, 0, 0⟩,
  ⟨2401, false, 4066987625216, 218696928000, 82, 0, 0⟩,
  ⟨2404, false, 2142842276608, 493574834944, 84, 0, 0⟩,
  ⟨2408, false, 1008970910464, 46898236160, 78, 0, 0⟩,
  ⟨2411, false, 527934573312, 115617712896, 76, 0, 0⟩,
  ⟨2415, true, 5802154412800, 854352087808, 41, 39, 46⟩]
private theorem cases720part18_good : cases720part18.all verified = true := by decide +kernel
private def cases720part24 : List Case := [
  ⟨2418, false, 16797270690560, 3603131157248, 88, 0, 0⟩,
  ⟨2419, false, 854352087808, 29718366976, 80, 0, 0⟩,
  ⟨2422, false, 991791041280, 167157320448, 80, 0, 0⟩,
  ⟨2426, false, 3946728540928, 98437843712, 82, 0, 0⟩,
  ⟨2431, false, 16316234353408, 3122094820096, 86, 0, 0⟩,
  ⟨2432, false, 2022583192320, 98437843712, 78, 0, 0⟩]
private theorem cases720part24_good : cases720part24.all verified = true := by decide +kernel
private def cases720part30 : List Case := [
  ⟨2436, false, 2160022145792, 235876797184, 80, 0, 0⟩,
  ⟨2440, false, 214401960704, 8243530496, 74, 0, 0⟩,
  ⟨2443, false, 454920129280, 42603268864, 78, 0, 0⟩,
  ⟨2447, false, 3959613442816, 111322745600, 84, 0, 0⟩,
  ⟨2452, false, 16329119255296, 3134979721984, 88, 0, 0⟩,
  ⟨2453, false, 2035468094208, 111322745600, 80, 0, 0⟩]
private theorem cases720part30_good : cases720part30.all verified = true := by decide +kernel
private def cases720part36 : List Case := [
  ⟨2456, false, 1073395419904, 248761699072, 82, 0, 0⟩,
  ⟨2460, false, 506459736832, 25423399680, 76, 0, 0⟩,
  ⟨2463, false, 265941568256, 59783138048, 74, 0, 0⟩,
  ⟨2466, false, 841467185920, 16833465088, 78, 0, 0⟩,
  ⟨2469, false, 1803539860224, 154272418560, 82, 0, 0⟩,
  ⟨2473, false, 15822313114368, 429150325504, 88, 0, 0⟩]
private theorem cases720part36_good : cases720part36.all verified = true := by decide +kernel
private def cases720part42 : List Case := [
  ⟨2478, false, 65300336364288, 12523778231040, 92, 0, 0⟩,
  ⟨2479, false, 8125731719936, 429150325504, 84, 0, 0⟩,
  ⟨2482, false, 4277441022720, 978906139392, 86, 0, 0⟩,
  ⟨2486, false, 1047625616128, 85552941824, 78, 0, 0⟩,
  ⟨2489, false, 257351633664, 51193203456, 74, 0, 0⟩,
  ⟨2493, true, 5806449380096, 858647055104, 41, 39, 46⟩]
private theorem cases720part42_good : cases720part42.all verified = true := by decide +kernel
theorem B199PureControlCases720 : controlCasesPart720.all verified = true := by
  change (cases720part0 ++ cases720part6 ++ cases720part12 ++ cases720part18 ++ cases720part24 ++ cases720part30 ++ cases720part36 ++ cases720part42).all verified = true
  simp only [List.all_append, cases720part0_good, cases720part6_good, cases720part12_good, cases720part18_good, cases720part24_good, cases720part30_good, cases720part36_good, cases720part42_good, Bool.and_true]
end P199.Control
