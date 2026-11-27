module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
private def cases576part0 : List Case := [
⟨1864, false, 32648921238272, 6260642171648, 88, 0, 0⟩,
  ⟨1865, false, 4061618916096, 213328218880, 80, 0, 0⟩,
  ⟨1868, false, 2137473567488, 488206125824, 82, 0, 0⟩,
  ⟨1875, true, 5788195769088, 840393444096, 41, 39, 46⟩,
  ⟨1878, false, 16783312046848, 3589172513536, 88, 0, 0⟩,
  ⟨1879, false, 840393444096, 15759723264, 80, 0, 0⟩]
private theorem cases576part0_good : cases576part0.all verified = true := by decide +kernel
private def cases576part6 : List Case := [
  ⟨1882, false, 977832397568, 153198676736, 80, 0, 0⟩,
  ⟨1886, false, 3932769897216, 84479200000, 82, 0, 0⟩,
  ⟨1891, false, 16302275709696, 3108136176384, 86, 0, 0⟩,
  ⟨1892, false, 2008624548608, 84479200000, 78, 0, 0⟩,
  ⟨1896, false, 2146063502080, 221918153472, 80, 0, 0⟩,
  ⟨1899, false, 3348654344960, 50119461632, 80, 0, 0⟩]
private theorem cases576part6_good : cases576part6.all verified = true := by decide +kernel
private def cases576part12 : List Case := [
  ⟨1902, false, 7196945042176, 599875275520, 84, 0, 0⟩,
  ⟨1906, false, 63272038058752, 1699386903296, 90, 0, 0⟩,
  ⟨1911, false, 261184131058432, 50077898525440, 94, 0, 0⟩,
  ⟨1912, false, 32485712481024, 1699386903296, 86, 0, 0⟩,
  ⟨1915, false, 17092549692160, 3898410158848, 88, 0, 0⟩,
  ⟨1921, false, 6715908705024, 118838938368, 82, 0, 0⟩]
private theorem cases576part12_good : cases576part12.all verified = true := by decide +kernel
private def cases576part18 : List Case := [
  ⟨1924, false, 14412490099456, 1218350566144, 86, 0, 0⟩,
  ⟨1928, false, 126562676132608, 3417373821696, 92, 0, 0⟩,
  ⟨1933, false, 522386862131968, 100174397065984, 96, 0, 0⟩,
  ⟨1934, false, 64990024977152, 3417373821696, 88, 0, 0⟩,
  ⟨1937, false, 34203699399424, 7815420332800, 90, 0, 0⟩,
  ⟨1940, false, 53445152885504, 668594752256, 90, 0, 0⟩]
private theorem cases576part18_good : cases576part18.all verified = true := by decide +kernel
private def cases576part24 : List Case := [
  ⟨1943, false, 115017804040960, 9464687774464, 94, 0, 0⟩,
  ⟨1947, false, 1012219292306176, 27056873818880, 100, 0, 0⟩,
  ⟨1952, false, 4178812780301056, 801113059773184, 104, 0, 0⟩,
  ⟨1953, false, 519638083062528, 27056873818880, 96, 0, 0⟩,
  ⟨1956, false, 273347478440704, 62241245907712, 98, 0, 0⟩,
  ⟨1960, false, 128211943574272, 5066641263360, 92, 0, 0⟩]
private theorem cases576part24_good : cases576part24.all verified = true := by decide +kernel
private def cases576part30 : List Case := [
  ⟨1963, false, 66639292418816, 13862734285568, 96, 0, 0⟩,
  ⟨1967, true, 741739431873280, 108420734274304, 48, 46, 53⟩,
  ⟨1970, false, 2149114315426560, 460264455162624, 102, 0, 0⟩,
  ⟨1971, false, 108420734274304, 2867618007808, 94, 0, 0⟩,
  ⟨1974, false, 126012920318720, 20459804052224, 94, 0, 0⟩,
  ⟨1978, false, 504244920273664, 11663711030016, 96, 0, 0⟩]
private theorem cases576part30_good : cases576part30.all verified = true := by decide +kernel
private def cases576part36 : List Case := [
  ⟨1983, false, 2087541664271104, 398691804007168, 100, 0, 0⟩,
  ⟨1984, false, 257954315651840, 11663711030016, 92, 0, 0⟩,
  ⟨1988, false, 275546501696256, 29255897074432, 94, 0, 0⟩,
  ⟨1992, false, 107321222646528, 1768106380032, 92, 0, 0⟩,
  ⟨1995, false, 230466524957440, 19360292424448, 96, 0, 0⟩,
  ⟨1999, false, 2024869501487872, 54544664513280, 102, 0, 0⟩]
private theorem cases576part36_good : cases576part36.all verified = true := by decide +kernel
private def cases576part42 : List Case := [
  ⟨2004, false, 8358056477477632, 1602657036421888, 106, 0, 0⟩,
  ⟨2005, false, 1039707083000576, 54544664513280, 98, 0, 0⟩,
  ⟨2008, false, 547125873756928, 124913408690944, 100, 0, 0⟩,
  ⟨2012, false, 133709501713152, 10564199402240, 92, 0, 0⟩,
  ⟨2015, false, 32554431957760, 6166152891136, 88, 0, 0⟩,
  ⟨2019, true, 742838943501056, 109520245902080, 48, 46, 53⟩]
private theorem cases576part42_good : cases576part42.all verified = true := by decide +kernel
theorem B199PureControlCases576 : controlCasesPart576.all verified = true := by
  change (cases576part0 ++ cases576part6 ++ cases576part12 ++ cases576part18 ++ cases576part24 ++ cases576part30 ++ cases576part36 ++ cases576part42).all verified = true
  simp only [List.all_append, cases576part0_good, cases576part6_good, cases576part12_good, cases576part18_good, cases576part24_good, cases576part30_good, cases576part36_good, cases576part42_good, Bool.and_true]
end P199.Control
