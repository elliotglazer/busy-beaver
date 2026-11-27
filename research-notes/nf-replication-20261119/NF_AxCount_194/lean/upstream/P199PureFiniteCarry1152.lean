module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1152 : checkRange 1152 2 = true := rfl
private theorem half1152 : P199PureRanges.Between (fun i => check i = true) 1152 1154 := fun _ hl hu => checked_in_range verified1152 hl hu
private theorem verified1154 : checkRange 1154 2 = true := rfl
private theorem half1154 : P199PureRanges.Between (fun i => check i = true) 1154 1156 := fun _ hl hu => checked_in_range verified1154 hl hu
private theorem verified1156 : checkRange 1156 2 = true := rfl
private theorem half1156 : P199PureRanges.Between (fun i => check i = true) 1156 1158 := fun _ hl hu => checked_in_range verified1156 hl hu
private theorem verified1158 : checkRange 1158 2 = true := rfl
private theorem half1158 : P199PureRanges.Between (fun i => check i = true) 1158 1160 := fun _ hl hu => checked_in_range verified1158 hl hu
private theorem verified1160 : checkRange 1160 2 = true := rfl
private theorem half1160 : P199PureRanges.Between (fun i => check i = true) 1160 1162 := fun _ hl hu => checked_in_range verified1160 hl hu
private theorem verified1162 : checkRange 1162 2 = true := rfl
private theorem half1162 : P199PureRanges.Between (fun i => check i = true) 1162 1164 := fun _ hl hu => checked_in_range verified1162 hl hu
private theorem verified1164 : checkRange 1164 2 = true := rfl
private theorem half1164 : P199PureRanges.Between (fun i => check i = true) 1164 1166 := fun _ hl hu => checked_in_range verified1164 hl hu
private theorem verified1166 : checkRange 1166 2 = true := rfl
private theorem half1166 : P199PureRanges.Between (fun i => check i = true) 1166 1168 := fun _ hl hu => checked_in_range verified1166 hl hu
private theorem verified1168 : checkRange 1168 2 = true := rfl
private theorem half1168 : P199PureRanges.Between (fun i => check i = true) 1168 1170 := fun _ hl hu => checked_in_range verified1168 hl hu
private theorem verified1170 : checkRange 1170 2 = true := rfl
private theorem half1170 : P199PureRanges.Between (fun i => check i = true) 1170 1172 := fun _ hl hu => checked_in_range verified1170 hl hu
private theorem verified1172 : checkRange 1172 2 = true := rfl
private theorem half1172 : P199PureRanges.Between (fun i => check i = true) 1172 1174 := fun _ hl hu => checked_in_range verified1172 hl hu
private theorem verified1174 : checkRange 1174 2 = true := rfl
private theorem half1174 : P199PureRanges.Between (fun i => check i = true) 1174 1176 := fun _ hl hu => checked_in_range verified1174 hl hu
private theorem verified1176 : checkRange 1176 2 = true := rfl
private theorem half1176 : P199PureRanges.Between (fun i => check i = true) 1176 1178 := fun _ hl hu => checked_in_range verified1176 hl hu
private theorem verified1178 : checkRange 1178 2 = true := rfl
private theorem half1178 : P199PureRanges.Between (fun i => check i = true) 1178 1180 := fun _ hl hu => checked_in_range verified1178 hl hu
private theorem verified1180 : checkRange 1180 2 = true := rfl
private theorem half1180 : P199PureRanges.Between (fun i => check i = true) 1180 1182 := fun _ hl hu => checked_in_range verified1180 hl hu
private theorem verified1182 : checkRange 1182 2 = true := rfl
private theorem half1182 : P199PureRanges.Between (fun i => check i = true) 1182 1184 := fun _ hl hu => checked_in_range verified1182 hl hu
private theorem verified1184 : checkRange 1184 2 = true := rfl
private theorem half1184 : P199PureRanges.Between (fun i => check i = true) 1184 1186 := fun _ hl hu => checked_in_range verified1184 hl hu
private theorem verified1186 : checkRange 1186 2 = true := rfl
private theorem half1186 : P199PureRanges.Between (fun i => check i = true) 1186 1188 := fun _ hl hu => checked_in_range verified1186 hl hu
private theorem verified1188 : checkRange 1188 2 = true := rfl
private theorem half1188 : P199PureRanges.Between (fun i => check i = true) 1188 1190 := fun _ hl hu => checked_in_range verified1188 hl hu
private theorem verified1190 : checkRange 1190 2 = true := rfl
private theorem half1190 : P199PureRanges.Between (fun i => check i = true) 1190 1192 := fun _ hl hu => checked_in_range verified1190 hl hu
private theorem verified1192 : checkRange 1192 2 = true := rfl
private theorem half1192 : P199PureRanges.Between (fun i => check i = true) 1192 1194 := fun _ hl hu => checked_in_range verified1192 hl hu
private theorem verified1194 : checkRange 1194 2 = true := rfl
private theorem half1194 : P199PureRanges.Between (fun i => check i = true) 1194 1196 := fun _ hl hu => checked_in_range verified1194 hl hu
private theorem verified1196 : checkRange 1196 2 = true := rfl
private theorem half1196 : P199PureRanges.Between (fun i => check i = true) 1196 1198 := fun _ hl hu => checked_in_range verified1196 hl hu
private theorem verified1198 : checkRange 1198 2 = true := rfl
private theorem half1198 : P199PureRanges.Between (fun i => check i = true) 1198 1200 := fun _ hl hu => checked_in_range verified1198 hl hu
theorem block1152 : P199PureRanges.Between (fun i => check i = true) 1152 1200 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1152 (P199PureRanges.join half1154 half1156)) (P199PureRanges.join half1158 (P199PureRanges.join half1160 half1162))) (P199PureRanges.join (P199PureRanges.join half1164 (P199PureRanges.join half1166 half1168)) (P199PureRanges.join half1170 (P199PureRanges.join half1172 half1174)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1176 (P199PureRanges.join half1178 half1180)) (P199PureRanges.join half1182 (P199PureRanges.join half1184 half1186))) (P199PureRanges.join (P199PureRanges.join half1188 (P199PureRanges.join half1190 half1192)) (P199PureRanges.join half1194 (P199PureRanges.join half1196 half1198)))))
end P199.FiniteCarry.Pure
