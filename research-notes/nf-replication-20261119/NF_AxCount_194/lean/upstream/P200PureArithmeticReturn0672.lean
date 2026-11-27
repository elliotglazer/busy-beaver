module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified672 : checkRange 672 4 = true := rfl
private theorem half672 : P200PureRanges.Between (fun i => check i = true) 672 676 := fun _ hl hu => checked_in_range verified672 hl hu
private theorem verified676 : checkRange 676 4 = true := rfl
private theorem half676 : P200PureRanges.Between (fun i => check i = true) 676 680 := fun _ hl hu => checked_in_range verified676 hl hu
private theorem verified680 : checkRange 680 4 = true := rfl
private theorem half680 : P200PureRanges.Between (fun i => check i = true) 680 684 := fun _ hl hu => checked_in_range verified680 hl hu
private theorem verified684 : checkRange 684 4 = true := rfl
private theorem half684 : P200PureRanges.Between (fun i => check i = true) 684 688 := fun _ hl hu => checked_in_range verified684 hl hu
private theorem verified688 : checkRange 688 4 = true := rfl
private theorem half688 : P200PureRanges.Between (fun i => check i = true) 688 692 := fun _ hl hu => checked_in_range verified688 hl hu
private theorem verified692 : checkRange 692 4 = true := rfl
private theorem half692 : P200PureRanges.Between (fun i => check i = true) 692 696 := fun _ hl hu => checked_in_range verified692 hl hu
private theorem verified696 : checkRange 696 4 = true := rfl
private theorem half696 : P200PureRanges.Between (fun i => check i = true) 696 700 := fun _ hl hu => checked_in_range verified696 hl hu
private theorem verified700 : checkRange 700 4 = true := rfl
private theorem half700 : P200PureRanges.Between (fun i => check i = true) 700 704 := fun _ hl hu => checked_in_range verified700 hl hu
private theorem verified704 : checkRange 704 4 = true := rfl
private theorem half704 : P200PureRanges.Between (fun i => check i = true) 704 708 := fun _ hl hu => checked_in_range verified704 hl hu
private theorem verified708 : checkRange 708 4 = true := rfl
private theorem half708 : P200PureRanges.Between (fun i => check i = true) 708 712 := fun _ hl hu => checked_in_range verified708 hl hu
private theorem verified712 : checkRange 712 4 = true := rfl
private theorem half712 : P200PureRanges.Between (fun i => check i = true) 712 716 := fun _ hl hu => checked_in_range verified712 hl hu
private theorem verified716 : checkRange 716 4 = true := rfl
private theorem half716 : P200PureRanges.Between (fun i => check i = true) 716 720 := fun _ hl hu => checked_in_range verified716 hl hu
theorem block672 : P200PureRanges.Between (fun i => check i = true) 672 720 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half672 (P200PureRanges.join half676 half680)) (P200PureRanges.join half684 (P200PureRanges.join half688 half692))) (P200PureRanges.join (P200PureRanges.join half696 (P200PureRanges.join half700 half704)) (P200PureRanges.join half708 (P200PureRanges.join half712 half716))))
end P200.ArithmeticReturn.Pure
