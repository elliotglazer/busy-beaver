module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified6144 : checkRange 6144 2 = true := rfl
private theorem half6144 : P199PureRanges.Between (fun i => check i = true) 6144 6146 := fun _ hl hu => checked_in_range verified6144 hl hu
private theorem verified6146 : checkRange 6146 2 = true := rfl
private theorem half6146 : P199PureRanges.Between (fun i => check i = true) 6146 6148 := fun _ hl hu => checked_in_range verified6146 hl hu
private theorem verified6148 : checkRange 6148 2 = true := rfl
private theorem half6148 : P199PureRanges.Between (fun i => check i = true) 6148 6150 := fun _ hl hu => checked_in_range verified6148 hl hu
private theorem verified6150 : checkRange 6150 2 = true := rfl
private theorem half6150 : P199PureRanges.Between (fun i => check i = true) 6150 6152 := fun _ hl hu => checked_in_range verified6150 hl hu
private theorem verified6152 : checkRange 6152 2 = true := rfl
private theorem half6152 : P199PureRanges.Between (fun i => check i = true) 6152 6154 := fun _ hl hu => checked_in_range verified6152 hl hu
private theorem verified6154 : checkRange 6154 2 = true := rfl
private theorem half6154 : P199PureRanges.Between (fun i => check i = true) 6154 6156 := fun _ hl hu => checked_in_range verified6154 hl hu
private theorem verified6156 : checkRange 6156 2 = true := rfl
private theorem half6156 : P199PureRanges.Between (fun i => check i = true) 6156 6158 := fun _ hl hu => checked_in_range verified6156 hl hu
private theorem verified6158 : checkRange 6158 2 = true := rfl
private theorem half6158 : P199PureRanges.Between (fun i => check i = true) 6158 6160 := fun _ hl hu => checked_in_range verified6158 hl hu
private theorem verified6160 : checkRange 6160 2 = true := rfl
private theorem half6160 : P199PureRanges.Between (fun i => check i = true) 6160 6162 := fun _ hl hu => checked_in_range verified6160 hl hu
private theorem verified6162 : checkRange 6162 2 = true := rfl
private theorem half6162 : P199PureRanges.Between (fun i => check i = true) 6162 6164 := fun _ hl hu => checked_in_range verified6162 hl hu
private theorem verified6164 : checkRange 6164 2 = true := rfl
private theorem half6164 : P199PureRanges.Between (fun i => check i = true) 6164 6166 := fun _ hl hu => checked_in_range verified6164 hl hu
private theorem verified6166 : checkRange 6166 2 = true := rfl
private theorem half6166 : P199PureRanges.Between (fun i => check i = true) 6166 6168 := fun _ hl hu => checked_in_range verified6166 hl hu
private theorem verified6168 : checkRange 6168 2 = true := rfl
private theorem half6168 : P199PureRanges.Between (fun i => check i = true) 6168 6170 := fun _ hl hu => checked_in_range verified6168 hl hu
private theorem verified6170 : checkRange 6170 2 = true := rfl
private theorem half6170 : P199PureRanges.Between (fun i => check i = true) 6170 6172 := fun _ hl hu => checked_in_range verified6170 hl hu
private theorem verified6172 : checkRange 6172 2 = true := rfl
private theorem half6172 : P199PureRanges.Between (fun i => check i = true) 6172 6174 := fun _ hl hu => checked_in_range verified6172 hl hu
private theorem verified6174 : checkRange 6174 2 = true := rfl
private theorem half6174 : P199PureRanges.Between (fun i => check i = true) 6174 6176 := fun _ hl hu => checked_in_range verified6174 hl hu
private theorem verified6176 : checkRange 6176 2 = true := rfl
private theorem half6176 : P199PureRanges.Between (fun i => check i = true) 6176 6178 := fun _ hl hu => checked_in_range verified6176 hl hu
private theorem verified6178 : checkRange 6178 2 = true := rfl
private theorem half6178 : P199PureRanges.Between (fun i => check i = true) 6178 6180 := fun _ hl hu => checked_in_range verified6178 hl hu
private theorem verified6180 : checkRange 6180 2 = true := rfl
private theorem half6180 : P199PureRanges.Between (fun i => check i = true) 6180 6182 := fun _ hl hu => checked_in_range verified6180 hl hu
private theorem verified6182 : checkRange 6182 2 = true := rfl
private theorem half6182 : P199PureRanges.Between (fun i => check i = true) 6182 6184 := fun _ hl hu => checked_in_range verified6182 hl hu
private theorem verified6184 : checkRange 6184 2 = true := rfl
private theorem half6184 : P199PureRanges.Between (fun i => check i = true) 6184 6186 := fun _ hl hu => checked_in_range verified6184 hl hu
private theorem verified6186 : checkRange 6186 2 = true := rfl
private theorem half6186 : P199PureRanges.Between (fun i => check i = true) 6186 6188 := fun _ hl hu => checked_in_range verified6186 hl hu
private theorem verified6188 : checkRange 6188 2 = true := rfl
private theorem half6188 : P199PureRanges.Between (fun i => check i = true) 6188 6190 := fun _ hl hu => checked_in_range verified6188 hl hu
private theorem verified6190 : checkRange 6190 2 = true := rfl
private theorem half6190 : P199PureRanges.Between (fun i => check i = true) 6190 6192 := fun _ hl hu => checked_in_range verified6190 hl hu
theorem block6144 : P199PureRanges.Between (fun i => check i = true) 6144 6192 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half6144 (P199PureRanges.join half6146 half6148)) (P199PureRanges.join half6150 (P199PureRanges.join half6152 half6154))) (P199PureRanges.join (P199PureRanges.join half6156 (P199PureRanges.join half6158 half6160)) (P199PureRanges.join half6162 (P199PureRanges.join half6164 half6166)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half6168 (P199PureRanges.join half6170 half6172)) (P199PureRanges.join half6174 (P199PureRanges.join half6176 half6178))) (P199PureRanges.join (P199PureRanges.join half6180 (P199PureRanges.join half6182 half6184)) (P199PureRanges.join half6186 (P199PureRanges.join half6188 half6190)))))
end P199.FiniteCarry.Pure
