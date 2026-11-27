module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified4608 : checkRange 4608 2 = true := rfl
private theorem half4608 : P199PureRanges.Between (fun i => check i = true) 4608 4610 := fun _ hl hu => checked_in_range verified4608 hl hu
private theorem verified4610 : checkRange 4610 2 = true := rfl
private theorem half4610 : P199PureRanges.Between (fun i => check i = true) 4610 4612 := fun _ hl hu => checked_in_range verified4610 hl hu
private theorem verified4612 : checkRange 4612 2 = true := rfl
private theorem half4612 : P199PureRanges.Between (fun i => check i = true) 4612 4614 := fun _ hl hu => checked_in_range verified4612 hl hu
private theorem verified4614 : checkRange 4614 2 = true := rfl
private theorem half4614 : P199PureRanges.Between (fun i => check i = true) 4614 4616 := fun _ hl hu => checked_in_range verified4614 hl hu
private theorem verified4616 : checkRange 4616 2 = true := rfl
private theorem half4616 : P199PureRanges.Between (fun i => check i = true) 4616 4618 := fun _ hl hu => checked_in_range verified4616 hl hu
private theorem verified4618 : checkRange 4618 2 = true := rfl
private theorem half4618 : P199PureRanges.Between (fun i => check i = true) 4618 4620 := fun _ hl hu => checked_in_range verified4618 hl hu
private theorem verified4620 : checkRange 4620 2 = true := rfl
private theorem half4620 : P199PureRanges.Between (fun i => check i = true) 4620 4622 := fun _ hl hu => checked_in_range verified4620 hl hu
private theorem verified4622 : checkRange 4622 2 = true := rfl
private theorem half4622 : P199PureRanges.Between (fun i => check i = true) 4622 4624 := fun _ hl hu => checked_in_range verified4622 hl hu
private theorem verified4624 : checkRange 4624 2 = true := rfl
private theorem half4624 : P199PureRanges.Between (fun i => check i = true) 4624 4626 := fun _ hl hu => checked_in_range verified4624 hl hu
private theorem verified4626 : checkRange 4626 2 = true := rfl
private theorem half4626 : P199PureRanges.Between (fun i => check i = true) 4626 4628 := fun _ hl hu => checked_in_range verified4626 hl hu
private theorem verified4628 : checkRange 4628 2 = true := rfl
private theorem half4628 : P199PureRanges.Between (fun i => check i = true) 4628 4630 := fun _ hl hu => checked_in_range verified4628 hl hu
private theorem verified4630 : checkRange 4630 2 = true := rfl
private theorem half4630 : P199PureRanges.Between (fun i => check i = true) 4630 4632 := fun _ hl hu => checked_in_range verified4630 hl hu
private theorem verified4632 : checkRange 4632 2 = true := rfl
private theorem half4632 : P199PureRanges.Between (fun i => check i = true) 4632 4634 := fun _ hl hu => checked_in_range verified4632 hl hu
private theorem verified4634 : checkRange 4634 2 = true := rfl
private theorem half4634 : P199PureRanges.Between (fun i => check i = true) 4634 4636 := fun _ hl hu => checked_in_range verified4634 hl hu
private theorem verified4636 : checkRange 4636 2 = true := rfl
private theorem half4636 : P199PureRanges.Between (fun i => check i = true) 4636 4638 := fun _ hl hu => checked_in_range verified4636 hl hu
private theorem verified4638 : checkRange 4638 2 = true := rfl
private theorem half4638 : P199PureRanges.Between (fun i => check i = true) 4638 4640 := fun _ hl hu => checked_in_range verified4638 hl hu
private theorem verified4640 : checkRange 4640 2 = true := rfl
private theorem half4640 : P199PureRanges.Between (fun i => check i = true) 4640 4642 := fun _ hl hu => checked_in_range verified4640 hl hu
private theorem verified4642 : checkRange 4642 2 = true := rfl
private theorem half4642 : P199PureRanges.Between (fun i => check i = true) 4642 4644 := fun _ hl hu => checked_in_range verified4642 hl hu
private theorem verified4644 : checkRange 4644 2 = true := rfl
private theorem half4644 : P199PureRanges.Between (fun i => check i = true) 4644 4646 := fun _ hl hu => checked_in_range verified4644 hl hu
private theorem verified4646 : checkRange 4646 2 = true := rfl
private theorem half4646 : P199PureRanges.Between (fun i => check i = true) 4646 4648 := fun _ hl hu => checked_in_range verified4646 hl hu
private theorem verified4648 : checkRange 4648 2 = true := rfl
private theorem half4648 : P199PureRanges.Between (fun i => check i = true) 4648 4650 := fun _ hl hu => checked_in_range verified4648 hl hu
private theorem verified4650 : checkRange 4650 2 = true := rfl
private theorem half4650 : P199PureRanges.Between (fun i => check i = true) 4650 4652 := fun _ hl hu => checked_in_range verified4650 hl hu
private theorem verified4652 : checkRange 4652 2 = true := rfl
private theorem half4652 : P199PureRanges.Between (fun i => check i = true) 4652 4654 := fun _ hl hu => checked_in_range verified4652 hl hu
private theorem verified4654 : checkRange 4654 2 = true := rfl
private theorem half4654 : P199PureRanges.Between (fun i => check i = true) 4654 4656 := fun _ hl hu => checked_in_range verified4654 hl hu
theorem block4608 : P199PureRanges.Between (fun i => check i = true) 4608 4656 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4608 (P199PureRanges.join half4610 half4612)) (P199PureRanges.join half4614 (P199PureRanges.join half4616 half4618))) (P199PureRanges.join (P199PureRanges.join half4620 (P199PureRanges.join half4622 half4624)) (P199PureRanges.join half4626 (P199PureRanges.join half4628 half4630)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4632 (P199PureRanges.join half4634 half4636)) (P199PureRanges.join half4638 (P199PureRanges.join half4640 half4642))) (P199PureRanges.join (P199PureRanges.join half4644 (P199PureRanges.join half4646 half4648)) (P199PureRanges.join half4650 (P199PureRanges.join half4652 half4654)))))
end P199.FiniteCarry.Pure
