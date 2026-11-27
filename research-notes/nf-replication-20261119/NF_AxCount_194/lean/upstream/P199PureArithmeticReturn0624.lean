module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified624 : checkRange 624 4 = true := rfl
private theorem half624 : P199PureRanges.Between (fun i => check i = true) 624 628 := fun _ hl hu => checked_in_range verified624 hl hu
private theorem verified628 : checkRange 628 4 = true := rfl
private theorem half628 : P199PureRanges.Between (fun i => check i = true) 628 632 := fun _ hl hu => checked_in_range verified628 hl hu
private theorem verified632 : checkRange 632 4 = true := rfl
private theorem half632 : P199PureRanges.Between (fun i => check i = true) 632 636 := fun _ hl hu => checked_in_range verified632 hl hu
private theorem verified636 : checkRange 636 4 = true := rfl
private theorem half636 : P199PureRanges.Between (fun i => check i = true) 636 640 := fun _ hl hu => checked_in_range verified636 hl hu
private theorem verified640 : checkRange 640 4 = true := rfl
private theorem half640 : P199PureRanges.Between (fun i => check i = true) 640 644 := fun _ hl hu => checked_in_range verified640 hl hu
private theorem verified644 : checkRange 644 4 = true := rfl
private theorem half644 : P199PureRanges.Between (fun i => check i = true) 644 648 := fun _ hl hu => checked_in_range verified644 hl hu
private theorem verified648 : checkRange 648 4 = true := rfl
private theorem half648 : P199PureRanges.Between (fun i => check i = true) 648 652 := fun _ hl hu => checked_in_range verified648 hl hu
private theorem verified652 : checkRange 652 4 = true := rfl
private theorem half652 : P199PureRanges.Between (fun i => check i = true) 652 656 := fun _ hl hu => checked_in_range verified652 hl hu
private theorem verified656 : checkRange 656 4 = true := rfl
private theorem half656 : P199PureRanges.Between (fun i => check i = true) 656 660 := fun _ hl hu => checked_in_range verified656 hl hu
private theorem verified660 : checkRange 660 4 = true := rfl
private theorem half660 : P199PureRanges.Between (fun i => check i = true) 660 664 := fun _ hl hu => checked_in_range verified660 hl hu
private theorem verified664 : checkRange 664 4 = true := rfl
private theorem half664 : P199PureRanges.Between (fun i => check i = true) 664 668 := fun _ hl hu => checked_in_range verified664 hl hu
private theorem verified668 : checkRange 668 4 = true := rfl
private theorem half668 : P199PureRanges.Between (fun i => check i = true) 668 672 := fun _ hl hu => checked_in_range verified668 hl hu
theorem block624 : P199PureRanges.Between (fun i => check i = true) 624 672 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half624 (P199PureRanges.join half628 half632)) (P199PureRanges.join half636 (P199PureRanges.join half640 half644))) (P199PureRanges.join (P199PureRanges.join half648 (P199PureRanges.join half652 half656)) (P199PureRanges.join half660 (P199PureRanges.join half664 half668))))
end P199.ArithmeticReturn.Pure
