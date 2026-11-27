module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases480part0 : List Case := [
⟨1554, false, 522459876576000, 100247411510016, 98, 0, 0⟩,
  ⟨1555, false, 65063039421184, 3490388265728, 90, 0, 0⟩,
  ⟨1558, false, 34276713843456, 7888434776832, 92, 0, 0⟩,
  ⟨1562, false, 16134771985152, 741609196288, 86, 0, 0⟩,
  ⟨1565, false, 8438190590720, 1841120824064, 84, 0, 0⟩,
  ⟨1569, true, 92825708022528, 13660870822656, 45, 43, 50⟩]
private theorem cases480part0_good : cases480part0.all verified = true := by decide +kernel
private def cases480part6 : List Case := [
  ⟨1572, false, 268747568466688, 57641335933696, 96, 0, 0⟩,
  ⟨1573, false, 13660870822656, 466731289344, 88, 0, 0⟩,
  ⟨1576, false, 15859894078208, 2665754544896, 88, 0, 0⟩,
  ⟨1580, false, 63138894072576, 1566242917120, 90, 0, 0⟩,
  ⟨1585, false, 261050987072256, 49944754539264, 94, 0, 0⟩,
  ⟨1586, false, 32352568494848, 1566242917120, 86, 0, 0⟩]
private theorem cases480part6_good : cases480part6.all verified = true := by decide +kernel
private def cases480part12 : List Case := [
  ⟨1590, false, 34551591750400, 3765266172672, 88, 0, 0⟩,
  ⟨1594, false, 3421668788992, 123133905664, 82, 0, 0⟩,
  ⟨1597, false, 7269959486208, 672889719552, 86, 0, 0⟩,
  ⟨1601, false, 63345052502784, 1772401347328, 92, 0, 0⟩,
  ⟨1606, false, 261257145502464, 50150912969472, 96, 0, 0⟩,
  ⟨1607, false, 32558726925056, 1772401347328, 88, 0, 0⟩]
private theorem cases480part12_good : cases480part12.all verified = true := by decide +kernel
private def cases480part18 : List Case := [
  ⟨1610, false, 17165564136192, 3971424602880, 90, 0, 0⟩,
  ⟨1614, false, 8094593207040, 398011812608, 84, 0, 0⟩,
  ⟨1617, false, 4246302509824, 947767626496, 82, 0, 0⟩,
  ⟨1620, false, 13454712392448, 260572859136, 86, 0, 0⟩,
  ⟨1623, false, 28847875181312, 2459596114688, 90, 0, 0⟩,
  ⟨1627, false, 253148247247616, 6857642625792, 96, 0, 0⟩]
private theorem cases480part18_good : cases480part18.all verified = true := by decide +kernel
private def cases480part24 : List Case := [
  ⟨1632, false, 1044796619246336, 200371689114368, 100, 0, 0⟩,
  ⟨1633, false, 130002944936704, 6857642625792, 92, 0, 0⟩,
  ⟨1636, false, 68430293781248, 15653735648000, 94, 0, 0⟩,
  ⟨1640, false, 16753247275776, 1360084486912, 86, 0, 0⟩,
  ⟨1643, false, 4108863556352, 810328673024, 82, 0, 0⟩,
  ⟨1647, true, 92894427499264, 13729590299392, 45, 43, 50⟩]
private theorem cases480part24_good : cases480part24.all verified = true := by decide +kernel
private def cases480part30 : List Case := [
  ⟨1650, false, 268816287943424, 57710055410432, 96, 0, 0⟩,
  ⟨1651, false, 13729590299392, 535450766080, 88, 0, 0⟩,
  ⟨1654, false, 15928613554944, 2734474021632, 88, 0, 0⟩,
  ⟨1658, false, 63207613549312, 1634962393856, 90, 0, 0⟩,
  ⟨1663, false, 261119706548992, 50013474016000, 94, 0, 0⟩,
  ⟨1664, false, 32421287971584, 1634962393856, 86, 0, 0⟩]
private theorem cases480part30_good : cases480part30.all verified = true := by decide +kernel
private def cases480part36 : List Case := [
  ⟨1668, false, 34620311227136, 3833985649408, 88, 0, 0⟩,
  ⟨1673, true, 5783900801792, 836098476800, 43, 39, 46⟩,
  ⟨1676, false, 16779017079552, 3584877546240, 90, 0, 0⟩,
  ⟨1677, false, 836098476800, 11464755968, 82, 0, 0⟩,
  ⟨1680, false, 973537430272, 148903709440, 82, 0, 0⟩,
  ⟨1684, false, 3928474929920, 80184232704, 84, 0, 0⟩]
private theorem cases480part36_good : cases480part36.all verified = true := by decide +kernel
private def cases480part42 : List Case := [
  ⟨1689, false, 16297980742400, 3103841209088, 88, 0, 0⟩,
  ⟨1690, false, 2004329581312, 80184232704, 80, 0, 0⟩,
  ⟨1694, false, 2141768534784, 217623186176, 82, 0, 0⟩,
  ⟨1698, true, 5818260540160, 870458215168, 43, 39, 46⟩,
  ⟨1701, false, 16813376817920, 3619237284608, 90, 0, 0⟩,
  ⟨1702, false, 870458215168, 45824494336, 82, 0, 0⟩]
private theorem cases480part42_good : cases480part42.all verified = true := by decide +kernel
theorem B199PureControlCases480 : controlCasesPart480.all verified = true := by
  change (cases480part0 ++ cases480part6 ++ cases480part12 ++ cases480part18 ++ cases480part24 ++ cases480part30 ++ cases480part36 ++ cases480part42).all verified = true
  simp only [List.all_append, cases480part0_good, cases480part6_good, cases480part12_good, cases480part18_good, cases480part24_good, cases480part30_good, cases480part36_good, cases480part42_good, Bool.and_true]
end P199.Control
