module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified240 : checkRange 240 4 = true := rfl
private theorem half240 : P200PureRanges.Between (fun i => check i = true) 240 244 := fun _ hl hu => checked_in_range verified240 hl hu
private theorem verified244 : checkRange 244 4 = true := rfl
private theorem half244 : P200PureRanges.Between (fun i => check i = true) 244 248 := fun _ hl hu => checked_in_range verified244 hl hu
private theorem verified248 : checkRange 248 4 = true := rfl
private theorem half248 : P200PureRanges.Between (fun i => check i = true) 248 252 := fun _ hl hu => checked_in_range verified248 hl hu
private theorem verified252 : checkRange 252 4 = true := rfl
private theorem half252 : P200PureRanges.Between (fun i => check i = true) 252 256 := fun _ hl hu => checked_in_range verified252 hl hu
private theorem verified256 : checkRange 256 4 = true := rfl
private theorem half256 : P200PureRanges.Between (fun i => check i = true) 256 260 := fun _ hl hu => checked_in_range verified256 hl hu
private theorem verified260 : checkRange 260 4 = true := rfl
private theorem half260 : P200PureRanges.Between (fun i => check i = true) 260 264 := fun _ hl hu => checked_in_range verified260 hl hu
private theorem verified264 : checkRange 264 4 = true := rfl
private theorem half264 : P200PureRanges.Between (fun i => check i = true) 264 268 := fun _ hl hu => checked_in_range verified264 hl hu
private theorem verified268 : checkRange 268 4 = true := rfl
private theorem half268 : P200PureRanges.Between (fun i => check i = true) 268 272 := fun _ hl hu => checked_in_range verified268 hl hu
private theorem verified272 : checkRange 272 4 = true := rfl
private theorem half272 : P200PureRanges.Between (fun i => check i = true) 272 276 := fun _ hl hu => checked_in_range verified272 hl hu
private theorem verified276 : checkRange 276 4 = true := rfl
private theorem half276 : P200PureRanges.Between (fun i => check i = true) 276 280 := fun _ hl hu => checked_in_range verified276 hl hu
private theorem verified280 : checkRange 280 4 = true := rfl
private theorem half280 : P200PureRanges.Between (fun i => check i = true) 280 284 := fun _ hl hu => checked_in_range verified280 hl hu
private theorem verified284 : checkRange 284 4 = true := rfl
private theorem half284 : P200PureRanges.Between (fun i => check i = true) 284 288 := fun _ hl hu => checked_in_range verified284 hl hu
theorem block240 : P200PureRanges.Between (fun i => check i = true) 240 288 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half240 (P200PureRanges.join half244 half248)) (P200PureRanges.join half252 (P200PureRanges.join half256 half260))) (P200PureRanges.join (P200PureRanges.join half264 (P200PureRanges.join half268 half272)) (P200PureRanges.join half276 (P200PureRanges.join half280 half284))))
end P200.ArithmeticReturn.Pure
