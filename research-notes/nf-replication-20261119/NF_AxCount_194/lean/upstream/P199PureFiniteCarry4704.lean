module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified4704 : checkRange 4704 2 = true := rfl
private theorem half4704 : P199PureRanges.Between (fun i => check i = true) 4704 4706 := fun _ hl hu => checked_in_range verified4704 hl hu
private theorem verified4706 : checkRange 4706 2 = true := rfl
private theorem half4706 : P199PureRanges.Between (fun i => check i = true) 4706 4708 := fun _ hl hu => checked_in_range verified4706 hl hu
private theorem verified4708 : checkRange 4708 2 = true := rfl
private theorem half4708 : P199PureRanges.Between (fun i => check i = true) 4708 4710 := fun _ hl hu => checked_in_range verified4708 hl hu
private theorem verified4710 : checkRange 4710 2 = true := rfl
private theorem half4710 : P199PureRanges.Between (fun i => check i = true) 4710 4712 := fun _ hl hu => checked_in_range verified4710 hl hu
private theorem verified4712 : checkRange 4712 2 = true := rfl
private theorem half4712 : P199PureRanges.Between (fun i => check i = true) 4712 4714 := fun _ hl hu => checked_in_range verified4712 hl hu
private theorem verified4714 : checkRange 4714 2 = true := rfl
private theorem half4714 : P199PureRanges.Between (fun i => check i = true) 4714 4716 := fun _ hl hu => checked_in_range verified4714 hl hu
private theorem verified4716 : checkRange 4716 2 = true := rfl
private theorem half4716 : P199PureRanges.Between (fun i => check i = true) 4716 4718 := fun _ hl hu => checked_in_range verified4716 hl hu
private theorem verified4718 : checkRange 4718 2 = true := rfl
private theorem half4718 : P199PureRanges.Between (fun i => check i = true) 4718 4720 := fun _ hl hu => checked_in_range verified4718 hl hu
private theorem verified4720 : checkRange 4720 2 = true := rfl
private theorem half4720 : P199PureRanges.Between (fun i => check i = true) 4720 4722 := fun _ hl hu => checked_in_range verified4720 hl hu
private theorem verified4722 : checkRange 4722 2 = true := rfl
private theorem half4722 : P199PureRanges.Between (fun i => check i = true) 4722 4724 := fun _ hl hu => checked_in_range verified4722 hl hu
private theorem verified4724 : checkRange 4724 2 = true := rfl
private theorem half4724 : P199PureRanges.Between (fun i => check i = true) 4724 4726 := fun _ hl hu => checked_in_range verified4724 hl hu
private theorem verified4726 : checkRange 4726 2 = true := rfl
private theorem half4726 : P199PureRanges.Between (fun i => check i = true) 4726 4728 := fun _ hl hu => checked_in_range verified4726 hl hu
private theorem verified4728 : checkRange 4728 2 = true := rfl
private theorem half4728 : P199PureRanges.Between (fun i => check i = true) 4728 4730 := fun _ hl hu => checked_in_range verified4728 hl hu
private theorem verified4730 : checkRange 4730 2 = true := rfl
private theorem half4730 : P199PureRanges.Between (fun i => check i = true) 4730 4732 := fun _ hl hu => checked_in_range verified4730 hl hu
private theorem verified4732 : checkRange 4732 2 = true := rfl
private theorem half4732 : P199PureRanges.Between (fun i => check i = true) 4732 4734 := fun _ hl hu => checked_in_range verified4732 hl hu
private theorem verified4734 : checkRange 4734 2 = true := rfl
private theorem half4734 : P199PureRanges.Between (fun i => check i = true) 4734 4736 := fun _ hl hu => checked_in_range verified4734 hl hu
private theorem verified4736 : checkRange 4736 2 = true := rfl
private theorem half4736 : P199PureRanges.Between (fun i => check i = true) 4736 4738 := fun _ hl hu => checked_in_range verified4736 hl hu
private theorem verified4738 : checkRange 4738 2 = true := rfl
private theorem half4738 : P199PureRanges.Between (fun i => check i = true) 4738 4740 := fun _ hl hu => checked_in_range verified4738 hl hu
private theorem verified4740 : checkRange 4740 2 = true := rfl
private theorem half4740 : P199PureRanges.Between (fun i => check i = true) 4740 4742 := fun _ hl hu => checked_in_range verified4740 hl hu
private theorem verified4742 : checkRange 4742 2 = true := rfl
private theorem half4742 : P199PureRanges.Between (fun i => check i = true) 4742 4744 := fun _ hl hu => checked_in_range verified4742 hl hu
private theorem verified4744 : checkRange 4744 2 = true := rfl
private theorem half4744 : P199PureRanges.Between (fun i => check i = true) 4744 4746 := fun _ hl hu => checked_in_range verified4744 hl hu
private theorem verified4746 : checkRange 4746 2 = true := rfl
private theorem half4746 : P199PureRanges.Between (fun i => check i = true) 4746 4748 := fun _ hl hu => checked_in_range verified4746 hl hu
private theorem verified4748 : checkRange 4748 2 = true := rfl
private theorem half4748 : P199PureRanges.Between (fun i => check i = true) 4748 4750 := fun _ hl hu => checked_in_range verified4748 hl hu
private theorem verified4750 : checkRange 4750 2 = true := rfl
private theorem half4750 : P199PureRanges.Between (fun i => check i = true) 4750 4752 := fun _ hl hu => checked_in_range verified4750 hl hu
theorem block4704 : P199PureRanges.Between (fun i => check i = true) 4704 4752 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4704 (P199PureRanges.join half4706 half4708)) (P199PureRanges.join half4710 (P199PureRanges.join half4712 half4714))) (P199PureRanges.join (P199PureRanges.join half4716 (P199PureRanges.join half4718 half4720)) (P199PureRanges.join half4722 (P199PureRanges.join half4724 half4726)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4728 (P199PureRanges.join half4730 half4732)) (P199PureRanges.join half4734 (P199PureRanges.join half4736 half4738))) (P199PureRanges.join (P199PureRanges.join half4740 (P199PureRanges.join half4742 half4744)) (P199PureRanges.join half4746 (P199PureRanges.join half4748 half4750)))))
end P199.FiniteCarry.Pure
