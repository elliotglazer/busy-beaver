module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified96 : checkRange 96 4 = true := rfl
private theorem half96 : P200PureRanges.Between (fun i => check i = true) 96 100 := fun _ hl hu => checked_in_range verified96 hl hu
private theorem verified100 : checkRange 100 4 = true := rfl
private theorem half100 : P200PureRanges.Between (fun i => check i = true) 100 104 := fun _ hl hu => checked_in_range verified100 hl hu
private theorem verified104 : checkRange 104 4 = true := rfl
private theorem half104 : P200PureRanges.Between (fun i => check i = true) 104 108 := fun _ hl hu => checked_in_range verified104 hl hu
private theorem verified108 : checkRange 108 4 = true := rfl
private theorem half108 : P200PureRanges.Between (fun i => check i = true) 108 112 := fun _ hl hu => checked_in_range verified108 hl hu
private theorem verified112 : checkRange 112 4 = true := rfl
private theorem half112 : P200PureRanges.Between (fun i => check i = true) 112 116 := fun _ hl hu => checked_in_range verified112 hl hu
private theorem verified116 : checkRange 116 4 = true := rfl
private theorem half116 : P200PureRanges.Between (fun i => check i = true) 116 120 := fun _ hl hu => checked_in_range verified116 hl hu
private theorem verified120 : checkRange 120 4 = true := rfl
private theorem half120 : P200PureRanges.Between (fun i => check i = true) 120 124 := fun _ hl hu => checked_in_range verified120 hl hu
private theorem verified124 : checkRange 124 4 = true := rfl
private theorem half124 : P200PureRanges.Between (fun i => check i = true) 124 128 := fun _ hl hu => checked_in_range verified124 hl hu
private theorem verified128 : checkRange 128 4 = true := rfl
private theorem half128 : P200PureRanges.Between (fun i => check i = true) 128 132 := fun _ hl hu => checked_in_range verified128 hl hu
private theorem verified132 : checkRange 132 4 = true := rfl
private theorem half132 : P200PureRanges.Between (fun i => check i = true) 132 136 := fun _ hl hu => checked_in_range verified132 hl hu
private theorem verified136 : checkRange 136 4 = true := rfl
private theorem half136 : P200PureRanges.Between (fun i => check i = true) 136 140 := fun _ hl hu => checked_in_range verified136 hl hu
private theorem verified140 : checkRange 140 4 = true := rfl
private theorem half140 : P200PureRanges.Between (fun i => check i = true) 140 144 := fun _ hl hu => checked_in_range verified140 hl hu
theorem block96 : P200PureRanges.Between (fun i => check i = true) 96 144 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half96 (P200PureRanges.join half100 half104)) (P200PureRanges.join half108 (P200PureRanges.join half112 half116))) (P200PureRanges.join (P200PureRanges.join half120 (P200PureRanges.join half124 half128)) (P200PureRanges.join half132 (P200PureRanges.join half136 half140))))
end P200.ArithmeticReturn.Pure
