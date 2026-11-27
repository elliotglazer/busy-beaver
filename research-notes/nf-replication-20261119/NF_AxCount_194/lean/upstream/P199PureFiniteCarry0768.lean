module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified768 : checkRange 768 2 = true := rfl
private theorem half768 : P199PureRanges.Between (fun i => check i = true) 768 770 := fun _ hl hu => checked_in_range verified768 hl hu
private theorem verified770 : checkRange 770 2 = true := rfl
private theorem half770 : P199PureRanges.Between (fun i => check i = true) 770 772 := fun _ hl hu => checked_in_range verified770 hl hu
private theorem verified772 : checkRange 772 2 = true := rfl
private theorem half772 : P199PureRanges.Between (fun i => check i = true) 772 774 := fun _ hl hu => checked_in_range verified772 hl hu
private theorem verified774 : checkRange 774 2 = true := rfl
private theorem half774 : P199PureRanges.Between (fun i => check i = true) 774 776 := fun _ hl hu => checked_in_range verified774 hl hu
private theorem verified776 : checkRange 776 2 = true := rfl
private theorem half776 : P199PureRanges.Between (fun i => check i = true) 776 778 := fun _ hl hu => checked_in_range verified776 hl hu
private theorem verified778 : checkRange 778 2 = true := rfl
private theorem half778 : P199PureRanges.Between (fun i => check i = true) 778 780 := fun _ hl hu => checked_in_range verified778 hl hu
private theorem verified780 : checkRange 780 2 = true := rfl
private theorem half780 : P199PureRanges.Between (fun i => check i = true) 780 782 := fun _ hl hu => checked_in_range verified780 hl hu
private theorem verified782 : checkRange 782 2 = true := rfl
private theorem half782 : P199PureRanges.Between (fun i => check i = true) 782 784 := fun _ hl hu => checked_in_range verified782 hl hu
private theorem verified784 : checkRange 784 2 = true := rfl
private theorem half784 : P199PureRanges.Between (fun i => check i = true) 784 786 := fun _ hl hu => checked_in_range verified784 hl hu
private theorem verified786 : checkRange 786 2 = true := rfl
private theorem half786 : P199PureRanges.Between (fun i => check i = true) 786 788 := fun _ hl hu => checked_in_range verified786 hl hu
private theorem verified788 : checkRange 788 2 = true := rfl
private theorem half788 : P199PureRanges.Between (fun i => check i = true) 788 790 := fun _ hl hu => checked_in_range verified788 hl hu
private theorem verified790 : checkRange 790 2 = true := rfl
private theorem half790 : P199PureRanges.Between (fun i => check i = true) 790 792 := fun _ hl hu => checked_in_range verified790 hl hu
private theorem verified792 : checkRange 792 2 = true := rfl
private theorem half792 : P199PureRanges.Between (fun i => check i = true) 792 794 := fun _ hl hu => checked_in_range verified792 hl hu
private theorem verified794 : checkRange 794 2 = true := rfl
private theorem half794 : P199PureRanges.Between (fun i => check i = true) 794 796 := fun _ hl hu => checked_in_range verified794 hl hu
private theorem verified796 : checkRange 796 2 = true := rfl
private theorem half796 : P199PureRanges.Between (fun i => check i = true) 796 798 := fun _ hl hu => checked_in_range verified796 hl hu
private theorem verified798 : checkRange 798 2 = true := rfl
private theorem half798 : P199PureRanges.Between (fun i => check i = true) 798 800 := fun _ hl hu => checked_in_range verified798 hl hu
private theorem verified800 : checkRange 800 2 = true := rfl
private theorem half800 : P199PureRanges.Between (fun i => check i = true) 800 802 := fun _ hl hu => checked_in_range verified800 hl hu
private theorem verified802 : checkRange 802 2 = true := rfl
private theorem half802 : P199PureRanges.Between (fun i => check i = true) 802 804 := fun _ hl hu => checked_in_range verified802 hl hu
private theorem verified804 : checkRange 804 2 = true := rfl
private theorem half804 : P199PureRanges.Between (fun i => check i = true) 804 806 := fun _ hl hu => checked_in_range verified804 hl hu
private theorem verified806 : checkRange 806 2 = true := rfl
private theorem half806 : P199PureRanges.Between (fun i => check i = true) 806 808 := fun _ hl hu => checked_in_range verified806 hl hu
private theorem verified808 : checkRange 808 2 = true := rfl
private theorem half808 : P199PureRanges.Between (fun i => check i = true) 808 810 := fun _ hl hu => checked_in_range verified808 hl hu
private theorem verified810 : checkRange 810 2 = true := rfl
private theorem half810 : P199PureRanges.Between (fun i => check i = true) 810 812 := fun _ hl hu => checked_in_range verified810 hl hu
private theorem verified812 : checkRange 812 2 = true := rfl
private theorem half812 : P199PureRanges.Between (fun i => check i = true) 812 814 := fun _ hl hu => checked_in_range verified812 hl hu
private theorem verified814 : checkRange 814 2 = true := rfl
private theorem half814 : P199PureRanges.Between (fun i => check i = true) 814 816 := fun _ hl hu => checked_in_range verified814 hl hu
theorem block768 : P199PureRanges.Between (fun i => check i = true) 768 816 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half768 (P199PureRanges.join half770 half772)) (P199PureRanges.join half774 (P199PureRanges.join half776 half778))) (P199PureRanges.join (P199PureRanges.join half780 (P199PureRanges.join half782 half784)) (P199PureRanges.join half786 (P199PureRanges.join half788 half790)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half792 (P199PureRanges.join half794 half796)) (P199PureRanges.join half798 (P199PureRanges.join half800 half802))) (P199PureRanges.join (P199PureRanges.join half804 (P199PureRanges.join half806 half808)) (P199PureRanges.join half810 (P199PureRanges.join half812 half814)))))
end P199.FiniteCarry.Pure
