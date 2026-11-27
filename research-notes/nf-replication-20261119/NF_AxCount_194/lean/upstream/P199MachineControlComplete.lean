module
public import P199CtrlWitness
public meta import P199CtrlWitness

public import B199PureControlCases0
public import B199PureControlCases48
public import B199PureControlCases96
public import B199PureControlCases144
public import B199PureControlCases192
public import B199PureControlCases240
public import B199PureControlCases288
public import B199PureControlCases336
public import B199PureControlCases384
public import B199PureControlCases432
public import B199PureControlCases480
public import B199PureControlCases528
public import B199PureControlCases576
public import B199PureControlCases624
public import B199PureControlCases672
public import B199PureControlCases720
public import B199PureControlCases768
public import B199PureControlCases816
public import B199PureControlCases864
public import B199PureControlCases912
public import B199PureControlCases960
public import B199PureControlCases1008
public import B199PureControlCases1056
public import Shared199Coverage
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P199.Control
theorem cases_verified : controlCases.all verified = true := by
  simp only [controlCases, List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, B199PureControlCases0, B199PureControlCases48, B199PureControlCases96, B199PureControlCases144, B199PureControlCases192, B199PureControlCases240, B199PureControlCases288, B199PureControlCases336, B199PureControlCases384, B199PureControlCases432, B199PureControlCases480, B199PureControlCases528, B199PureControlCases576, B199PureControlCases624, B199PureControlCases672, B199PureControlCases720, B199PureControlCases768, B199PureControlCases816, B199PureControlCases864, B199PureControlCases912, B199PureControlCases960, B199PureControlCases1008, B199PureControlCases1056]
theorem coverage : controlCases.map Case.pc = (List.range 3446).filter (fun i => isControl (Source.siteAt i)) := shared_coverage
theorem all_control_steps (i : Nat) (hi : i < 3446) (h : isControl (Source.siteAt i) = true) :
    ∃ c ∈ controlCases, c.pc = i ∧ verified c = true := by
  have hm : i ∈ (List.range 3446).filter (fun j => isControl (Source.siteAt j)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi, h⟩
  rw [← coverage] at hm
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  exact ⟨c,hc,he,List.all_eq_true.mp cases_verified c hc⟩
end P199.Control
#print axioms P199.Control.all_control_steps
