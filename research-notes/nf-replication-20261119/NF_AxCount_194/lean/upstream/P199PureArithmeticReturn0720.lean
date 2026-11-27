module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified720 : checkRange 720 4 = true := rfl
private theorem half720 : P199PureRanges.Between (fun i => check i = true) 720 724 := fun _ hl hu => checked_in_range verified720 hl hu
private theorem verified724 : checkRange 724 4 = true := rfl
private theorem half724 : P199PureRanges.Between (fun i => check i = true) 724 728 := fun _ hl hu => checked_in_range verified724 hl hu
private theorem verified728 : checkRange 728 4 = true := rfl
private theorem half728 : P199PureRanges.Between (fun i => check i = true) 728 732 := fun _ hl hu => checked_in_range verified728 hl hu
private theorem verified732 : checkRange 732 4 = true := rfl
private theorem half732 : P199PureRanges.Between (fun i => check i = true) 732 736 := fun _ hl hu => checked_in_range verified732 hl hu
private theorem verified736 : checkRange 736 4 = true := rfl
private theorem half736 : P199PureRanges.Between (fun i => check i = true) 736 740 := fun _ hl hu => checked_in_range verified736 hl hu
private theorem verified740 : checkRange 740 4 = true := rfl
private theorem half740 : P199PureRanges.Between (fun i => check i = true) 740 744 := fun _ hl hu => checked_in_range verified740 hl hu
private theorem verified744 : checkRange 744 4 = true := rfl
private theorem half744 : P199PureRanges.Between (fun i => check i = true) 744 748 := fun _ hl hu => checked_in_range verified744 hl hu
private theorem verified748 : checkRange 748 4 = true := rfl
private theorem half748 : P199PureRanges.Between (fun i => check i = true) 748 752 := fun _ hl hu => checked_in_range verified748 hl hu
private theorem verified752 : checkRange 752 4 = true := rfl
private theorem half752 : P199PureRanges.Between (fun i => check i = true) 752 756 := fun _ hl hu => checked_in_range verified752 hl hu
private theorem verified756 : checkRange 756 4 = true := rfl
private theorem half756 : P199PureRanges.Between (fun i => check i = true) 756 760 := fun _ hl hu => checked_in_range verified756 hl hu
private theorem verified760 : checkRange 760 4 = true := rfl
private theorem half760 : P199PureRanges.Between (fun i => check i = true) 760 764 := fun _ hl hu => checked_in_range verified760 hl hu
private theorem verified764 : checkRange 764 4 = true := rfl
private theorem half764 : P199PureRanges.Between (fun i => check i = true) 764 768 := fun _ hl hu => checked_in_range verified764 hl hu
theorem block720 : P199PureRanges.Between (fun i => check i = true) 720 768 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half720 (P199PureRanges.join half724 half728)) (P199PureRanges.join half732 (P199PureRanges.join half736 half740))) (P199PureRanges.join (P199PureRanges.join half744 (P199PureRanges.join half748 half752)) (P199PureRanges.join half756 (P199PureRanges.join half760 half764))))
end P199.ArithmeticReturn.Pure
