module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified144 : checkRange 144 4 = true := rfl
private theorem half144 : P200PureRanges.Between (fun i => check i = true) 144 148 := fun _ hl hu => checked_in_range verified144 hl hu
private theorem verified148 : checkRange 148 4 = true := rfl
private theorem half148 : P200PureRanges.Between (fun i => check i = true) 148 152 := fun _ hl hu => checked_in_range verified148 hl hu
private theorem verified152 : checkRange 152 4 = true := rfl
private theorem half152 : P200PureRanges.Between (fun i => check i = true) 152 156 := fun _ hl hu => checked_in_range verified152 hl hu
private theorem verified156 : checkRange 156 4 = true := rfl
private theorem half156 : P200PureRanges.Between (fun i => check i = true) 156 160 := fun _ hl hu => checked_in_range verified156 hl hu
private theorem verified160 : checkRange 160 4 = true := rfl
private theorem half160 : P200PureRanges.Between (fun i => check i = true) 160 164 := fun _ hl hu => checked_in_range verified160 hl hu
private theorem verified164 : checkRange 164 4 = true := rfl
private theorem half164 : P200PureRanges.Between (fun i => check i = true) 164 168 := fun _ hl hu => checked_in_range verified164 hl hu
private theorem verified168 : checkRange 168 4 = true := rfl
private theorem half168 : P200PureRanges.Between (fun i => check i = true) 168 172 := fun _ hl hu => checked_in_range verified168 hl hu
private theorem verified172 : checkRange 172 4 = true := rfl
private theorem half172 : P200PureRanges.Between (fun i => check i = true) 172 176 := fun _ hl hu => checked_in_range verified172 hl hu
private theorem verified176 : checkRange 176 4 = true := rfl
private theorem half176 : P200PureRanges.Between (fun i => check i = true) 176 180 := fun _ hl hu => checked_in_range verified176 hl hu
private theorem verified180 : checkRange 180 4 = true := rfl
private theorem half180 : P200PureRanges.Between (fun i => check i = true) 180 184 := fun _ hl hu => checked_in_range verified180 hl hu
private theorem verified184 : checkRange 184 4 = true := rfl
private theorem half184 : P200PureRanges.Between (fun i => check i = true) 184 188 := fun _ hl hu => checked_in_range verified184 hl hu
private theorem verified188 : checkRange 188 4 = true := rfl
private theorem half188 : P200PureRanges.Between (fun i => check i = true) 188 192 := fun _ hl hu => checked_in_range verified188 hl hu
theorem block144 : P200PureRanges.Between (fun i => check i = true) 144 192 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half144 (P200PureRanges.join half148 half152)) (P200PureRanges.join half156 (P200PureRanges.join half160 half164))) (P200PureRanges.join (P200PureRanges.join half168 (P200PureRanges.join half172 half176)) (P200PureRanges.join half180 (P200PureRanges.join half184 half188))))
end P200.ArithmeticReturn.Pure
