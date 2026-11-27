module
public import Q201ControlCoverageBlock000
public import Q201ControlCoverageBlock001
public import Q201ControlCoverageBlock002
public import Q201ControlCoverageBlock003
public import Q201ControlCoverageBlock004
public import Q201ControlCoverageBlock005
public import Q201ControlCoverageBlock006
public import Q201ControlCoverageBlock007
public import Q201ControlCoverageBlock008
public import Q201ControlCoverageBlock009
public import Q201ControlCoverageBlock010
public import Q201ControlCoverageBlock011
public import Q201ControlCoverageBlock012
public import Q201ControlCoverageBlock013
public import Q201ControlCoverageBlock014
public import Q201ControlCoverageBlock015
public import Q201ControlCoverageBlock016
public import Q201ControlCoverageBlock017
public import Q201ControlCoverageBlock018
public import Q201ControlCoverageBlock019
public import Q201ControlCoverageBlock020
public import Q201ControlCoverageBlock021
public import Q201ControlCoverageBlock022
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Control
theorem control_coverage_pure : controlCases.map Case.pc = (List.range 3446).filter (fun i => isControl (Source.siteAt i)) := by
  rw [List.range_eq_range']
  change _ = eligibleControl 0 3446
  simp only [controlCases,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil,List.append_nil,coverControl0,coverControl1,coverControl2,coverControl3,coverControl4,coverControl5,coverControl6,coverControl7,coverControl8,coverControl9,coverControl10,coverControl11,coverControl12,coverControl13,coverControl14,coverControl15,coverControl16,coverControl17,coverControl18,coverControl19,coverControl20,coverControl21,coverControl22]
  rw [ eligibleControl_append 3276 148 22]
  rw [ eligibleControl_append 3118 158 170]
  rw [ eligibleControl_append 2961 157 328]
  rw [ eligibleControl_append 2807 154 485]
  rw [ eligibleControl_append 2649 158 639]
  rw [ eligibleControl_append 2491 158 797]
  rw [ eligibleControl_append 2335 156 955]
  rw [ eligibleControl_append 2183 152 1111]
  rw [ eligibleControl_append 2026 157 1263]
  rw [ eligibleControl_append 1870 156 1420]
  rw [ eligibleControl_append 1711 159 1576]
  rw [ eligibleControl_append 1553 158 1735]
  rw [ eligibleControl_append 1392 161 1893]
  rw [ eligibleControl_append 1236 156 2054]
  rw [ eligibleControl_append 1080 156 2210]
  rw [ eligibleControl_append 924 156 2366]
  rw [ eligibleControl_append 768 156 2522]
  rw [ eligibleControl_append 614 154 2678]
  rw [ eligibleControl_append 458 156 2832]
  rw [ eligibleControl_append 304 154 2988]
  rw [ eligibleControl_append 150 154 3142]
  exact eligibleControl_append 0 150 3296
#print axioms control_coverage_pure
end P201.Control
