module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified480 : checkRange 480 4 = true := rfl
private theorem half480 : P199PureRanges.Between (fun i => check i = true) 480 484 := fun _ hl hu => checked_in_range verified480 hl hu
private theorem verified484 : checkRange 484 4 = true := rfl
private theorem half484 : P199PureRanges.Between (fun i => check i = true) 484 488 := fun _ hl hu => checked_in_range verified484 hl hu
private theorem verified488 : checkRange 488 4 = true := rfl
private theorem half488 : P199PureRanges.Between (fun i => check i = true) 488 492 := fun _ hl hu => checked_in_range verified488 hl hu
private theorem verified492 : checkRange 492 4 = true := rfl
private theorem half492 : P199PureRanges.Between (fun i => check i = true) 492 496 := fun _ hl hu => checked_in_range verified492 hl hu
private theorem verified496 : checkRange 496 4 = true := rfl
private theorem half496 : P199PureRanges.Between (fun i => check i = true) 496 500 := fun _ hl hu => checked_in_range verified496 hl hu
private theorem verified500 : checkRange 500 4 = true := rfl
private theorem half500 : P199PureRanges.Between (fun i => check i = true) 500 504 := fun _ hl hu => checked_in_range verified500 hl hu
private theorem verified504 : checkRange 504 4 = true := rfl
private theorem half504 : P199PureRanges.Between (fun i => check i = true) 504 508 := fun _ hl hu => checked_in_range verified504 hl hu
private theorem verified508 : checkRange 508 4 = true := rfl
private theorem half508 : P199PureRanges.Between (fun i => check i = true) 508 512 := fun _ hl hu => checked_in_range verified508 hl hu
private theorem verified512 : checkRange 512 4 = true := rfl
private theorem half512 : P199PureRanges.Between (fun i => check i = true) 512 516 := fun _ hl hu => checked_in_range verified512 hl hu
private theorem verified516 : checkRange 516 4 = true := rfl
private theorem half516 : P199PureRanges.Between (fun i => check i = true) 516 520 := fun _ hl hu => checked_in_range verified516 hl hu
private theorem verified520 : checkRange 520 4 = true := rfl
private theorem half520 : P199PureRanges.Between (fun i => check i = true) 520 524 := fun _ hl hu => checked_in_range verified520 hl hu
private theorem verified524 : checkRange 524 4 = true := rfl
private theorem half524 : P199PureRanges.Between (fun i => check i = true) 524 528 := fun _ hl hu => checked_in_range verified524 hl hu
theorem block480 : P199PureRanges.Between (fun i => check i = true) 480 528 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half480 (P199PureRanges.join half484 half488)) (P199PureRanges.join half492 (P199PureRanges.join half496 half500))) (P199PureRanges.join (P199PureRanges.join half504 (P199PureRanges.join half508 half512)) (P199PureRanges.join half516 (P199PureRanges.join half520 half524))))
end P199.ArithmeticReturn.Pure
