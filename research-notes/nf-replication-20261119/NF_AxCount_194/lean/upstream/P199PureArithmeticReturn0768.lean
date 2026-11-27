module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified768 : checkRange 768 4 = true := rfl
private theorem half768 : P199PureRanges.Between (fun i => check i = true) 768 772 := fun _ hl hu => checked_in_range verified768 hl hu
private theorem verified772 : checkRange 772 4 = true := rfl
private theorem half772 : P199PureRanges.Between (fun i => check i = true) 772 776 := fun _ hl hu => checked_in_range verified772 hl hu
private theorem verified776 : checkRange 776 4 = true := rfl
private theorem half776 : P199PureRanges.Between (fun i => check i = true) 776 780 := fun _ hl hu => checked_in_range verified776 hl hu
private theorem verified780 : checkRange 780 4 = true := rfl
private theorem half780 : P199PureRanges.Between (fun i => check i = true) 780 784 := fun _ hl hu => checked_in_range verified780 hl hu
private theorem verified784 : checkRange 784 4 = true := rfl
private theorem half784 : P199PureRanges.Between (fun i => check i = true) 784 788 := fun _ hl hu => checked_in_range verified784 hl hu
private theorem verified788 : checkRange 788 4 = true := rfl
private theorem half788 : P199PureRanges.Between (fun i => check i = true) 788 792 := fun _ hl hu => checked_in_range verified788 hl hu
private theorem verified792 : checkRange 792 4 = true := rfl
private theorem half792 : P199PureRanges.Between (fun i => check i = true) 792 796 := fun _ hl hu => checked_in_range verified792 hl hu
private theorem verified796 : checkRange 796 4 = true := rfl
private theorem half796 : P199PureRanges.Between (fun i => check i = true) 796 800 := fun _ hl hu => checked_in_range verified796 hl hu
private theorem verified800 : checkRange 800 4 = true := rfl
private theorem half800 : P199PureRanges.Between (fun i => check i = true) 800 804 := fun _ hl hu => checked_in_range verified800 hl hu
private theorem verified804 : checkRange 804 4 = true := rfl
private theorem half804 : P199PureRanges.Between (fun i => check i = true) 804 808 := fun _ hl hu => checked_in_range verified804 hl hu
private theorem verified808 : checkRange 808 4 = true := rfl
private theorem half808 : P199PureRanges.Between (fun i => check i = true) 808 812 := fun _ hl hu => checked_in_range verified808 hl hu
private theorem verified812 : checkRange 812 4 = true := rfl
private theorem half812 : P199PureRanges.Between (fun i => check i = true) 812 816 := fun _ hl hu => checked_in_range verified812 hl hu
theorem block768 : P199PureRanges.Between (fun i => check i = true) 768 816 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half768 (P199PureRanges.join half772 half776)) (P199PureRanges.join half780 (P199PureRanges.join half784 half788))) (P199PureRanges.join (P199PureRanges.join half792 (P199PureRanges.join half796 half800)) (P199PureRanges.join half804 (P199PureRanges.join half808 half812))))
end P199.ArithmeticReturn.Pure
