module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3600 : checkRange 3600 2 = true := rfl
private theorem half3600 : P199PureRanges.Between (fun i => check i = true) 3600 3602 := fun _ hl hu => checked_in_range verified3600 hl hu
private theorem verified3602 : checkRange 3602 2 = true := rfl
private theorem half3602 : P199PureRanges.Between (fun i => check i = true) 3602 3604 := fun _ hl hu => checked_in_range verified3602 hl hu
private theorem verified3604 : checkRange 3604 2 = true := rfl
private theorem half3604 : P199PureRanges.Between (fun i => check i = true) 3604 3606 := fun _ hl hu => checked_in_range verified3604 hl hu
private theorem verified3606 : checkRange 3606 2 = true := rfl
private theorem half3606 : P199PureRanges.Between (fun i => check i = true) 3606 3608 := fun _ hl hu => checked_in_range verified3606 hl hu
private theorem verified3608 : checkRange 3608 2 = true := rfl
private theorem half3608 : P199PureRanges.Between (fun i => check i = true) 3608 3610 := fun _ hl hu => checked_in_range verified3608 hl hu
private theorem verified3610 : checkRange 3610 2 = true := rfl
private theorem half3610 : P199PureRanges.Between (fun i => check i = true) 3610 3612 := fun _ hl hu => checked_in_range verified3610 hl hu
private theorem verified3612 : checkRange 3612 2 = true := rfl
private theorem half3612 : P199PureRanges.Between (fun i => check i = true) 3612 3614 := fun _ hl hu => checked_in_range verified3612 hl hu
private theorem verified3614 : checkRange 3614 2 = true := rfl
private theorem half3614 : P199PureRanges.Between (fun i => check i = true) 3614 3616 := fun _ hl hu => checked_in_range verified3614 hl hu
private theorem verified3616 : checkRange 3616 2 = true := rfl
private theorem half3616 : P199PureRanges.Between (fun i => check i = true) 3616 3618 := fun _ hl hu => checked_in_range verified3616 hl hu
private theorem verified3618 : checkRange 3618 2 = true := rfl
private theorem half3618 : P199PureRanges.Between (fun i => check i = true) 3618 3620 := fun _ hl hu => checked_in_range verified3618 hl hu
private theorem verified3620 : checkRange 3620 2 = true := rfl
private theorem half3620 : P199PureRanges.Between (fun i => check i = true) 3620 3622 := fun _ hl hu => checked_in_range verified3620 hl hu
private theorem verified3622 : checkRange 3622 2 = true := rfl
private theorem half3622 : P199PureRanges.Between (fun i => check i = true) 3622 3624 := fun _ hl hu => checked_in_range verified3622 hl hu
private theorem verified3624 : checkRange 3624 2 = true := rfl
private theorem half3624 : P199PureRanges.Between (fun i => check i = true) 3624 3626 := fun _ hl hu => checked_in_range verified3624 hl hu
private theorem verified3626 : checkRange 3626 2 = true := rfl
private theorem half3626 : P199PureRanges.Between (fun i => check i = true) 3626 3628 := fun _ hl hu => checked_in_range verified3626 hl hu
private theorem verified3628 : checkRange 3628 2 = true := rfl
private theorem half3628 : P199PureRanges.Between (fun i => check i = true) 3628 3630 := fun _ hl hu => checked_in_range verified3628 hl hu
private theorem verified3630 : checkRange 3630 2 = true := rfl
private theorem half3630 : P199PureRanges.Between (fun i => check i = true) 3630 3632 := fun _ hl hu => checked_in_range verified3630 hl hu
private theorem verified3632 : checkRange 3632 2 = true := rfl
private theorem half3632 : P199PureRanges.Between (fun i => check i = true) 3632 3634 := fun _ hl hu => checked_in_range verified3632 hl hu
private theorem verified3634 : checkRange 3634 2 = true := rfl
private theorem half3634 : P199PureRanges.Between (fun i => check i = true) 3634 3636 := fun _ hl hu => checked_in_range verified3634 hl hu
private theorem verified3636 : checkRange 3636 2 = true := rfl
private theorem half3636 : P199PureRanges.Between (fun i => check i = true) 3636 3638 := fun _ hl hu => checked_in_range verified3636 hl hu
private theorem verified3638 : checkRange 3638 2 = true := rfl
private theorem half3638 : P199PureRanges.Between (fun i => check i = true) 3638 3640 := fun _ hl hu => checked_in_range verified3638 hl hu
private theorem verified3640 : checkRange 3640 2 = true := rfl
private theorem half3640 : P199PureRanges.Between (fun i => check i = true) 3640 3642 := fun _ hl hu => checked_in_range verified3640 hl hu
private theorem verified3642 : checkRange 3642 2 = true := rfl
private theorem half3642 : P199PureRanges.Between (fun i => check i = true) 3642 3644 := fun _ hl hu => checked_in_range verified3642 hl hu
private theorem verified3644 : checkRange 3644 2 = true := rfl
private theorem half3644 : P199PureRanges.Between (fun i => check i = true) 3644 3646 := fun _ hl hu => checked_in_range verified3644 hl hu
private theorem verified3646 : checkRange 3646 2 = true := rfl
private theorem half3646 : P199PureRanges.Between (fun i => check i = true) 3646 3648 := fun _ hl hu => checked_in_range verified3646 hl hu
theorem block3600 : P199PureRanges.Between (fun i => check i = true) 3600 3648 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3600 (P199PureRanges.join half3602 half3604)) (P199PureRanges.join half3606 (P199PureRanges.join half3608 half3610))) (P199PureRanges.join (P199PureRanges.join half3612 (P199PureRanges.join half3614 half3616)) (P199PureRanges.join half3618 (P199PureRanges.join half3620 half3622)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3624 (P199PureRanges.join half3626 half3628)) (P199PureRanges.join half3630 (P199PureRanges.join half3632 half3634))) (P199PureRanges.join (P199PureRanges.join half3636 (P199PureRanges.join half3638 half3640)) (P199PureRanges.join half3642 (P199PureRanges.join half3644 half3646)))))
end P199.FiniteCarry.Pure
