module
public import P200CtrlWitness
public meta import P200CtrlWitness

public import PureControlCases0
public import PureControlCases48
public import PureControlCases96
public import PureControlCases144
public import PureControlCases192
public import PureControlCases240
public import PureControlCases288
public import PureControlCases336
public import PureControlCases384
public import PureControlCases432
public import PureControlCases480
public import PureControlCases528
public import PureControlCases576
public import PureControlCases624
public import PureControlCases672
public import PureControlCases720
public import PureControlCases768
public import PureControlCases816
public import PureControlCases864
public import PureControlCases912
public import PureControlCases960
public import PureControlCases1008
public import PureControlCases1056
public import Q200ControlCoverage
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Control
theorem cases_verified : controlCases.all verified = true := by
  simp only [controlCases, List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, PureControlCases0, PureControlCases48, PureControlCases96, PureControlCases144, PureControlCases192, PureControlCases240, PureControlCases288, PureControlCases336, PureControlCases384, PureControlCases432, PureControlCases480, PureControlCases528, PureControlCases576, PureControlCases624, PureControlCases672, PureControlCases720, PureControlCases768, PureControlCases816, PureControlCases864, PureControlCases912, PureControlCases960, PureControlCases1008, PureControlCases1056]
theorem coverage : controlCases.map Case.pc = (List.range 3446).filter (fun i => isControl (Source.siteAt i)) := control_coverage_pure
theorem all_control_steps (i : Nat) (hi : i < 3446) (h : isControl (Source.siteAt i) = true) :
    ∃ c ∈ controlCases, c.pc = i ∧ verified c = true := by
  have hm : i ∈ (List.range 3446).filter (fun j => isControl (Source.siteAt j)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi, h⟩
  rw [← coverage] at hm
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  exact ⟨c,hc,he,List.all_eq_true.mp cases_verified c hc⟩
end P200.Control
#print axioms P200.Control.all_control_steps
