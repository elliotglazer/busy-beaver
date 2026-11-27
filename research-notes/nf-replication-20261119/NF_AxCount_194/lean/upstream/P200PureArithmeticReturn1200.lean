module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1200 : checkRange 1200 4 = true := rfl
private theorem half1200 : P200PureRanges.Between (fun i => check i = true) 1200 1204 := fun _ hl hu => checked_in_range verified1200 hl hu
private theorem verified1204 : checkRange 1204 4 = true := rfl
private theorem half1204 : P200PureRanges.Between (fun i => check i = true) 1204 1208 := fun _ hl hu => checked_in_range verified1204 hl hu
private theorem verified1208 : checkRange 1208 4 = true := rfl
private theorem half1208 : P200PureRanges.Between (fun i => check i = true) 1208 1212 := fun _ hl hu => checked_in_range verified1208 hl hu
private theorem verified1212 : checkRange 1212 4 = true := rfl
private theorem half1212 : P200PureRanges.Between (fun i => check i = true) 1212 1216 := fun _ hl hu => checked_in_range verified1212 hl hu
private theorem verified1216 : checkRange 1216 4 = true := rfl
private theorem half1216 : P200PureRanges.Between (fun i => check i = true) 1216 1220 := fun _ hl hu => checked_in_range verified1216 hl hu
private theorem verified1220 : checkRange 1220 4 = true := rfl
private theorem half1220 : P200PureRanges.Between (fun i => check i = true) 1220 1224 := fun _ hl hu => checked_in_range verified1220 hl hu
private theorem verified1224 : checkRange 1224 4 = true := rfl
private theorem half1224 : P200PureRanges.Between (fun i => check i = true) 1224 1228 := fun _ hl hu => checked_in_range verified1224 hl hu
private theorem verified1228 : checkRange 1228 4 = true := rfl
private theorem half1228 : P200PureRanges.Between (fun i => check i = true) 1228 1232 := fun _ hl hu => checked_in_range verified1228 hl hu
private theorem verified1232 : checkRange 1232 4 = true := rfl
private theorem half1232 : P200PureRanges.Between (fun i => check i = true) 1232 1236 := fun _ hl hu => checked_in_range verified1232 hl hu
private theorem verified1236 : checkRange 1236 4 = true := rfl
private theorem half1236 : P200PureRanges.Between (fun i => check i = true) 1236 1240 := fun _ hl hu => checked_in_range verified1236 hl hu
private theorem verified1240 : checkRange 1240 4 = true := rfl
private theorem half1240 : P200PureRanges.Between (fun i => check i = true) 1240 1244 := fun _ hl hu => checked_in_range verified1240 hl hu
private theorem verified1244 : checkRange 1244 4 = true := rfl
private theorem half1244 : P200PureRanges.Between (fun i => check i = true) 1244 1248 := fun _ hl hu => checked_in_range verified1244 hl hu
theorem block1200 : P200PureRanges.Between (fun i => check i = true) 1200 1248 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1200 (P200PureRanges.join half1204 half1208)) (P200PureRanges.join half1212 (P200PureRanges.join half1216 half1220))) (P200PureRanges.join (P200PureRanges.join half1224 (P200PureRanges.join half1228 half1232)) (P200PureRanges.join half1236 (P200PureRanges.join half1240 half1244))))
end P200.ArithmeticReturn.Pure
