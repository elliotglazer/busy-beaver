module
public import Q200ControlCoverageBlock000
public import Q200ControlCoverageBlock001
public import Q200ControlCoverageBlock002
public import Q200ControlCoverageBlock003
public import Q200ControlCoverageBlock004
public import Q200ControlCoverageBlock005
public import Q200ControlCoverageBlock006
public import Q200ControlCoverageBlock007
public import Q200ControlCoverageBlock008
public import Q200ControlCoverageBlock009
public import Q200ControlCoverageBlock010
public import Q200ControlCoverageBlock011
public import Q200ControlCoverageBlock012
public import Q200ControlCoverageBlock013
public import Q200ControlCoverageBlock014
public import Q200ControlCoverageBlock015
public import Q200ControlCoverageBlock016
public import Q200ControlCoverageBlock017
public import Q200ControlCoverageBlock018
public import Q200ControlCoverageBlock019
public import Q200ControlCoverageBlock020
public import Q200ControlCoverageBlock021
public import Q200ControlCoverageBlock022
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Control
theorem control_coverage_pure : controlCases.map Case.pc = (List.range 3446).filter (fun i => isControl (Source.siteAt i)) := by
  rw [List.range_eq_range']
  change _ = eligibleControl 0 3446
  simp only [controlCases,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil,List.append_nil,coverControl0,coverControl1,coverControl2,coverControl3,coverControl4,coverControl5,coverControl6,coverControl7,coverControl8,coverControl9,coverControl10,coverControl11,coverControl12,coverControl13,coverControl14,coverControl15,coverControl16,coverControl17,coverControl18,coverControl19,coverControl20,coverControl21,coverControl22]
  rw [ eligibleControl_append 3276 148 22]
  rw [ eligibleControl_append 3119 157 170]
  rw [ eligibleControl_append 2964 155 327]
  rw [ eligibleControl_append 2807 157 482]
  rw [ eligibleControl_append 2650 157 639]
  rw [ eligibleControl_append 2496 154 796]
  rw [ eligibleControl_append 2340 156 950]
  rw [ eligibleControl_append 2182 158 1106]
  rw [ eligibleControl_append 2022 160 1264]
  rw [ eligibleControl_append 1864 158 1424]
  rw [ eligibleControl_append 1705 159 1582]
  rw [ eligibleControl_append 1554 151 1741]
  rw [ eligibleControl_append 1398 156 1892]
  rw [ eligibleControl_append 1237 161 2048]
  rw [ eligibleControl_append 1080 157 2209]
  rw [ eligibleControl_append 924 156 2366]
  rw [ eligibleControl_append 771 153 2522]
  rw [ eligibleControl_append 614 157 2675]
  rw [ eligibleControl_append 458 156 2832]
  rw [ eligibleControl_append 304 154 2988]
  rw [ eligibleControl_append 150 154 3142]
  exact eligibleControl_append 0 150 3296
#print axioms control_coverage_pure
end P200.Control
