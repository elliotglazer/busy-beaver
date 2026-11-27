module
public import Q201CarryCoverageBlock000
public import Q201CarryCoverageBlock001
public import Q201CarryCoverageBlock002
public import Q201CarryCoverageBlock003
public import Q201CarryCoverageBlock004
public import Q201CarryCoverageBlock005
public import Q201CarryCoverageBlock006
public import Q201CarryCoverageBlock007
public import Q201CarryCoverageBlock008
public import Q201CarryCoverageBlock009
public import Q201CarryCoverageBlock010
public import Q201CarryCoverageBlock011
public import Q201CarryCoverageBlock012
public import Q201CarryCoverageBlock013
public import Q201CarryCoverageBlock014
public import Q201CarryCoverageBlock015
public import Q201CarryCoverageBlock016
public import Q201CarryCoverageBlock017
public import Q201CarryCoverageBlock018
public import Q201CarryCoverageBlock019
public import Q201CarryCoverageBlock020
public import Q201CarryCoverageBlock021
public import Q201CarryCoverageBlock022
public import Q201CarryCoverageBlock023
public import Q201CarryCoverageBlock024
public import Q201CarryCoverageBlock025
public import Q201CarryCoverageBlock026
public import Q201CarryCoverageBlock027
public import Q201CarryCoverageBlock028
public import Q201CarryCoverageBlock029
public import Q201CarryCoverageBlock030
public import Q201CarryCoverageBlock031
public import Q201CarryCoverageBlock032
public import Q201CarryCoverageBlock033
public import Q201CarryCoverageBlock034
public import Q201CarryCoverageBlock035
public import Q201CarryCoverageBlock036
public import Q201CarryCoverageBlock037
public import Q201CarryCoverageBlock038
public import Q201CarryCoverageBlock039
public import Q201CarryCoverageBlock040
public import Q201CarryCoverageBlock041
public import Q201CarryCoverageBlock042
public import Q201CarryCoverageBlock043
public import Q201CarryCoverageBlock044
public import Q201CarryCoverageBlock045
public import Q201CarryCoverageBlock046
public import Q201CarryCoverageBlock047
public import Q201CarryCoverageBlock048
public import Q201CarryCoverageBlock049
public import Q201CarryCoverageBlock050
public import Q201CarryCoverageBlock051
public import Q201CarryCoverageBlock052
public import Q201CarryCoverageBlock053
public import Q201CarryCoverageBlock054
public import Q201CarryCoverageBlock055
public import Q201CarryCoverageBlock056
public import Q201CarryCoverageBlock057
public import Q201CarryCoverageBlock058
public import Q201CarryCoverageBlock059
public import Q201CarryCoverageBlock060
public import Q201CarryCoverageBlock061
public import Q201CarryCoverageBlock062
public import Q201CarryCoverageBlock063
public import Q201CarryCoverageBlock064
public import Q201CarryCoverageBlock065
public import Q201CarryCoverageBlock066
public import Q201CarryCoverageBlock067
public import Q201CarryCoverageBlock068
public import Q201CarryCoverageBlock069
public import Q201CarryCoverageBlock070
public import Q201CarryCoverageBlock071
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem carry_coverage_pure : carryCases.map (fun c => key c.pc c.zero) = keysBetween 0 6892 := by
  have rhs : keysBetween 0 6892 = eligibleCarry 0 6892 := by rw [keysBetween,eligibleCarry,List.range'_eq_map_range]
  rw [rhs]
  simp only [carryCases,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil,List.append_nil,coverCarry0,coverCarry1,coverCarry2,coverCarry3,coverCarry4,coverCarry5,coverCarry6,coverCarry7,coverCarry8,coverCarry9,coverCarry10,coverCarry11,coverCarry12,coverCarry13,coverCarry14,coverCarry15,coverCarry16,coverCarry17,coverCarry18,coverCarry19,coverCarry20,coverCarry21,coverCarry22,coverCarry23,coverCarry24,coverCarry25,coverCarry26,coverCarry27,coverCarry28,coverCarry29,coverCarry30,coverCarry31,coverCarry32,coverCarry33,coverCarry34,coverCarry35,coverCarry36,coverCarry37,coverCarry38,coverCarry39,coverCarry40,coverCarry41,coverCarry42,coverCarry43,coverCarry44,coverCarry45,coverCarry46,coverCarry47,coverCarry48,coverCarry49,coverCarry50,coverCarry51,coverCarry52,coverCarry53,coverCarry54,coverCarry55,coverCarry56,coverCarry57,coverCarry58,coverCarry59,coverCarry60,coverCarry61,coverCarry62,coverCarry63,coverCarry64,coverCarry65,coverCarry66,coverCarry67,coverCarry68,coverCarry69,coverCarry70,coverCarry71]
  rw [ eligibleCarry_append 6711 94 87]
  rw [ eligibleCarry_append 6618 93 181]
  rw [ eligibleCarry_append 6522 96 274]
  rw [ eligibleCarry_append 6427 95 370]
  rw [ eligibleCarry_append 6332 95 465]
  rw [ eligibleCarry_append 6234 98 560]
  rw [ eligibleCarry_append 6138 96 658]
  rw [ eligibleCarry_append 6042 96 754]
  rw [ eligibleCarry_append 5946 96 850]
  rw [ eligibleCarry_append 5852 94 946]
  rw [ eligibleCarry_append 5756 96 1040]
  rw [ eligibleCarry_append 5660 96 1136]
  rw [ eligibleCarry_append 5563 97 1232]
  rw [ eligibleCarry_append 5468 95 1329]
  rw [ eligibleCarry_append 5372 96 1424]
  rw [ eligibleCarry_append 5276 96 1520]
  rw [ eligibleCarry_append 5179 97 1616]
  rw [ eligibleCarry_append 5082 97 1713]
  rw [ eligibleCarry_append 4986 96 1810]
  rw [ eligibleCarry_append 4891 95 1906]
  rw [ eligibleCarry_append 4794 97 2001]
  rw [ eligibleCarry_append 4700 94 2098]
  rw [ eligibleCarry_append 4604 96 2192]
  rw [ eligibleCarry_append 4504 100 2288]
  rw [ eligibleCarry_append 4412 92 2388]
  rw [ eligibleCarry_append 4312 100 2480]
  rw [ eligibleCarry_append 4216 96 2580]
  rw [ eligibleCarry_append 4123 93 2676]
  rw [ eligibleCarry_append 4026 97 2769]
  rw [ eligibleCarry_append 3932 94 2866]
  rw [ eligibleCarry_append 3836 96 2960]
  rw [ eligibleCarry_append 3737 99 3056]
  rw [ eligibleCarry_append 3643 94 3155]
  rw [ eligibleCarry_append 3546 97 3249]
  rw [ eligibleCarry_append 3452 94 3346]
  rw [ eligibleCarry_append 3354 98 3440]
  rw [ eligibleCarry_append 3259 95 3538]
  rw [ eligibleCarry_append 3163 96 3633]
  rw [ eligibleCarry_append 3066 97 3729]
  rw [ eligibleCarry_append 2970 96 3826]
  rw [ eligibleCarry_append 2875 95 3922]
  rw [ eligibleCarry_append 2780 95 4017]
  rw [ eligibleCarry_append 2680 100 4112]
  rw [ eligibleCarry_append 2587 93 4212]
  rw [ eligibleCarry_append 2490 97 4305]
  rw [ eligibleCarry_append 2396 94 4402]
  rw [ eligibleCarry_append 2300 96 4496]
  rw [ eligibleCarry_append 2201 99 4592]
  rw [ eligibleCarry_append 2108 93 4691]
  rw [ eligibleCarry_append 2011 97 4784]
  rw [ eligibleCarry_append 1916 95 4881]
  rw [ eligibleCarry_append 1819 97 4976]
  rw [ eligibleCarry_append 1724 95 5073]
  rw [ eligibleCarry_append 1626 98 5168]
  rw [ eligibleCarry_append 1532 94 5266]
  rw [ eligibleCarry_append 1433 99 5360]
  rw [ eligibleCarry_append 1338 95 5459]
  rw [ eligibleCarry_append 1243 95 5554]
  rw [ eligibleCarry_append 1146 97 5649]
  rw [ eligibleCarry_append 1051 95 5746]
  rw [ eligibleCarry_append 956 95 5841]
  rw [ eligibleCarry_append 859 97 5936]
  rw [ eligibleCarry_append 760 99 6033]
  rw [ eligibleCarry_append 667 93 6132]
  rw [ eligibleCarry_append 570 97 6225]
  rw [ eligibleCarry_append 476 94 6322]
  rw [ eligibleCarry_append 377 99 6416]
  rw [ eligibleCarry_append 283 94 6515]
  rw [ eligibleCarry_append 185 98 6609]
  rw [ eligibleCarry_append 89 96 6707]
  exact eligibleCarry_append 0 89 6803
#print axioms carry_coverage_pure
end P201.Carry
