module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified720 : checkRange 720 2 = true := rfl
private theorem half720 : P199PureRanges.Between (fun i => check i = true) 720 722 := fun _ hl hu => checked_in_range verified720 hl hu
private theorem verified722 : checkRange 722 2 = true := rfl
private theorem half722 : P199PureRanges.Between (fun i => check i = true) 722 724 := fun _ hl hu => checked_in_range verified722 hl hu
private theorem verified724 : checkRange 724 2 = true := rfl
private theorem half724 : P199PureRanges.Between (fun i => check i = true) 724 726 := fun _ hl hu => checked_in_range verified724 hl hu
private theorem verified726 : checkRange 726 2 = true := rfl
private theorem half726 : P199PureRanges.Between (fun i => check i = true) 726 728 := fun _ hl hu => checked_in_range verified726 hl hu
private theorem verified728 : checkRange 728 2 = true := rfl
private theorem half728 : P199PureRanges.Between (fun i => check i = true) 728 730 := fun _ hl hu => checked_in_range verified728 hl hu
private theorem verified730 : checkRange 730 2 = true := rfl
private theorem half730 : P199PureRanges.Between (fun i => check i = true) 730 732 := fun _ hl hu => checked_in_range verified730 hl hu
private theorem verified732 : checkRange 732 2 = true := rfl
private theorem half732 : P199PureRanges.Between (fun i => check i = true) 732 734 := fun _ hl hu => checked_in_range verified732 hl hu
private theorem verified734 : checkRange 734 2 = true := rfl
private theorem half734 : P199PureRanges.Between (fun i => check i = true) 734 736 := fun _ hl hu => checked_in_range verified734 hl hu
private theorem verified736 : checkRange 736 2 = true := rfl
private theorem half736 : P199PureRanges.Between (fun i => check i = true) 736 738 := fun _ hl hu => checked_in_range verified736 hl hu
private theorem verified738 : checkRange 738 2 = true := rfl
private theorem half738 : P199PureRanges.Between (fun i => check i = true) 738 740 := fun _ hl hu => checked_in_range verified738 hl hu
private theorem verified740 : checkRange 740 2 = true := rfl
private theorem half740 : P199PureRanges.Between (fun i => check i = true) 740 742 := fun _ hl hu => checked_in_range verified740 hl hu
private theorem verified742 : checkRange 742 2 = true := rfl
private theorem half742 : P199PureRanges.Between (fun i => check i = true) 742 744 := fun _ hl hu => checked_in_range verified742 hl hu
private theorem verified744 : checkRange 744 2 = true := rfl
private theorem half744 : P199PureRanges.Between (fun i => check i = true) 744 746 := fun _ hl hu => checked_in_range verified744 hl hu
private theorem verified746 : checkRange 746 2 = true := rfl
private theorem half746 : P199PureRanges.Between (fun i => check i = true) 746 748 := fun _ hl hu => checked_in_range verified746 hl hu
private theorem verified748 : checkRange 748 2 = true := rfl
private theorem half748 : P199PureRanges.Between (fun i => check i = true) 748 750 := fun _ hl hu => checked_in_range verified748 hl hu
private theorem verified750 : checkRange 750 2 = true := rfl
private theorem half750 : P199PureRanges.Between (fun i => check i = true) 750 752 := fun _ hl hu => checked_in_range verified750 hl hu
private theorem verified752 : checkRange 752 2 = true := rfl
private theorem half752 : P199PureRanges.Between (fun i => check i = true) 752 754 := fun _ hl hu => checked_in_range verified752 hl hu
private theorem verified754 : checkRange 754 2 = true := rfl
private theorem half754 : P199PureRanges.Between (fun i => check i = true) 754 756 := fun _ hl hu => checked_in_range verified754 hl hu
private theorem verified756 : checkRange 756 2 = true := rfl
private theorem half756 : P199PureRanges.Between (fun i => check i = true) 756 758 := fun _ hl hu => checked_in_range verified756 hl hu
private theorem verified758 : checkRange 758 2 = true := rfl
private theorem half758 : P199PureRanges.Between (fun i => check i = true) 758 760 := fun _ hl hu => checked_in_range verified758 hl hu
private theorem verified760 : checkRange 760 2 = true := rfl
private theorem half760 : P199PureRanges.Between (fun i => check i = true) 760 762 := fun _ hl hu => checked_in_range verified760 hl hu
private theorem verified762 : checkRange 762 2 = true := rfl
private theorem half762 : P199PureRanges.Between (fun i => check i = true) 762 764 := fun _ hl hu => checked_in_range verified762 hl hu
private theorem verified764 : checkRange 764 2 = true := rfl
private theorem half764 : P199PureRanges.Between (fun i => check i = true) 764 766 := fun _ hl hu => checked_in_range verified764 hl hu
private theorem verified766 : checkRange 766 2 = true := rfl
private theorem half766 : P199PureRanges.Between (fun i => check i = true) 766 768 := fun _ hl hu => checked_in_range verified766 hl hu
theorem block720 : P199PureRanges.Between (fun i => check i = true) 720 768 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half720 (P199PureRanges.join half722 half724)) (P199PureRanges.join half726 (P199PureRanges.join half728 half730))) (P199PureRanges.join (P199PureRanges.join half732 (P199PureRanges.join half734 half736)) (P199PureRanges.join half738 (P199PureRanges.join half740 half742)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half744 (P199PureRanges.join half746 half748)) (P199PureRanges.join half750 (P199PureRanges.join half752 half754))) (P199PureRanges.join (P199PureRanges.join half756 (P199PureRanges.join half758 half760)) (P199PureRanges.join half762 (P199PureRanges.join half764 half766)))))
end P199.FiniteCarry.Pure
