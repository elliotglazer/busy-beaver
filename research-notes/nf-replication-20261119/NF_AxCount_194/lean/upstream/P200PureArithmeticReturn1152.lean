module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1152 : checkRange 1152 4 = true := rfl
private theorem half1152 : P200PureRanges.Between (fun i => check i = true) 1152 1156 := fun _ hl hu => checked_in_range verified1152 hl hu
private theorem verified1156 : checkRange 1156 4 = true := rfl
private theorem half1156 : P200PureRanges.Between (fun i => check i = true) 1156 1160 := fun _ hl hu => checked_in_range verified1156 hl hu
private theorem verified1160 : checkRange 1160 4 = true := rfl
private theorem half1160 : P200PureRanges.Between (fun i => check i = true) 1160 1164 := fun _ hl hu => checked_in_range verified1160 hl hu
private theorem verified1164 : checkRange 1164 4 = true := rfl
private theorem half1164 : P200PureRanges.Between (fun i => check i = true) 1164 1168 := fun _ hl hu => checked_in_range verified1164 hl hu
private theorem verified1168 : checkRange 1168 4 = true := rfl
private theorem half1168 : P200PureRanges.Between (fun i => check i = true) 1168 1172 := fun _ hl hu => checked_in_range verified1168 hl hu
private theorem verified1172 : checkRange 1172 4 = true := rfl
private theorem half1172 : P200PureRanges.Between (fun i => check i = true) 1172 1176 := fun _ hl hu => checked_in_range verified1172 hl hu
private theorem verified1176 : checkRange 1176 4 = true := rfl
private theorem half1176 : P200PureRanges.Between (fun i => check i = true) 1176 1180 := fun _ hl hu => checked_in_range verified1176 hl hu
private theorem verified1180 : checkRange 1180 4 = true := rfl
private theorem half1180 : P200PureRanges.Between (fun i => check i = true) 1180 1184 := fun _ hl hu => checked_in_range verified1180 hl hu
private theorem verified1184 : checkRange 1184 4 = true := rfl
private theorem half1184 : P200PureRanges.Between (fun i => check i = true) 1184 1188 := fun _ hl hu => checked_in_range verified1184 hl hu
private theorem verified1188 : checkRange 1188 4 = true := rfl
private theorem half1188 : P200PureRanges.Between (fun i => check i = true) 1188 1192 := fun _ hl hu => checked_in_range verified1188 hl hu
private theorem verified1192 : checkRange 1192 4 = true := rfl
private theorem half1192 : P200PureRanges.Between (fun i => check i = true) 1192 1196 := fun _ hl hu => checked_in_range verified1192 hl hu
private theorem verified1196 : checkRange 1196 4 = true := rfl
private theorem half1196 : P200PureRanges.Between (fun i => check i = true) 1196 1200 := fun _ hl hu => checked_in_range verified1196 hl hu
theorem block1152 : P200PureRanges.Between (fun i => check i = true) 1152 1200 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1152 (P200PureRanges.join half1156 half1160)) (P200PureRanges.join half1164 (P200PureRanges.join half1168 half1172))) (P200PureRanges.join (P200PureRanges.join half1176 (P200PureRanges.join half1180 half1184)) (P200PureRanges.join half1188 (P200PureRanges.join half1192 half1196))))
end P200.ArithmeticReturn.Pure
