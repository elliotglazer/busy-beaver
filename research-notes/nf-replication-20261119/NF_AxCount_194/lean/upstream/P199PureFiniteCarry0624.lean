module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified624 : checkRange 624 2 = true := rfl
private theorem half624 : P199PureRanges.Between (fun i => check i = true) 624 626 := fun _ hl hu => checked_in_range verified624 hl hu
private theorem verified626 : checkRange 626 2 = true := rfl
private theorem half626 : P199PureRanges.Between (fun i => check i = true) 626 628 := fun _ hl hu => checked_in_range verified626 hl hu
private theorem verified628 : checkRange 628 2 = true := rfl
private theorem half628 : P199PureRanges.Between (fun i => check i = true) 628 630 := fun _ hl hu => checked_in_range verified628 hl hu
private theorem verified630 : checkRange 630 2 = true := rfl
private theorem half630 : P199PureRanges.Between (fun i => check i = true) 630 632 := fun _ hl hu => checked_in_range verified630 hl hu
private theorem verified632 : checkRange 632 2 = true := rfl
private theorem half632 : P199PureRanges.Between (fun i => check i = true) 632 634 := fun _ hl hu => checked_in_range verified632 hl hu
private theorem verified634 : checkRange 634 2 = true := rfl
private theorem half634 : P199PureRanges.Between (fun i => check i = true) 634 636 := fun _ hl hu => checked_in_range verified634 hl hu
private theorem verified636 : checkRange 636 2 = true := rfl
private theorem half636 : P199PureRanges.Between (fun i => check i = true) 636 638 := fun _ hl hu => checked_in_range verified636 hl hu
private theorem verified638 : checkRange 638 2 = true := rfl
private theorem half638 : P199PureRanges.Between (fun i => check i = true) 638 640 := fun _ hl hu => checked_in_range verified638 hl hu
private theorem verified640 : checkRange 640 2 = true := rfl
private theorem half640 : P199PureRanges.Between (fun i => check i = true) 640 642 := fun _ hl hu => checked_in_range verified640 hl hu
private theorem verified642 : checkRange 642 2 = true := rfl
private theorem half642 : P199PureRanges.Between (fun i => check i = true) 642 644 := fun _ hl hu => checked_in_range verified642 hl hu
private theorem verified644 : checkRange 644 2 = true := rfl
private theorem half644 : P199PureRanges.Between (fun i => check i = true) 644 646 := fun _ hl hu => checked_in_range verified644 hl hu
private theorem verified646 : checkRange 646 2 = true := rfl
private theorem half646 : P199PureRanges.Between (fun i => check i = true) 646 648 := fun _ hl hu => checked_in_range verified646 hl hu
private theorem verified648 : checkRange 648 2 = true := rfl
private theorem half648 : P199PureRanges.Between (fun i => check i = true) 648 650 := fun _ hl hu => checked_in_range verified648 hl hu
private theorem verified650 : checkRange 650 2 = true := rfl
private theorem half650 : P199PureRanges.Between (fun i => check i = true) 650 652 := fun _ hl hu => checked_in_range verified650 hl hu
private theorem verified652 : checkRange 652 2 = true := rfl
private theorem half652 : P199PureRanges.Between (fun i => check i = true) 652 654 := fun _ hl hu => checked_in_range verified652 hl hu
private theorem verified654 : checkRange 654 2 = true := rfl
private theorem half654 : P199PureRanges.Between (fun i => check i = true) 654 656 := fun _ hl hu => checked_in_range verified654 hl hu
private theorem verified656 : checkRange 656 2 = true := rfl
private theorem half656 : P199PureRanges.Between (fun i => check i = true) 656 658 := fun _ hl hu => checked_in_range verified656 hl hu
private theorem verified658 : checkRange 658 2 = true := rfl
private theorem half658 : P199PureRanges.Between (fun i => check i = true) 658 660 := fun _ hl hu => checked_in_range verified658 hl hu
private theorem verified660 : checkRange 660 2 = true := rfl
private theorem half660 : P199PureRanges.Between (fun i => check i = true) 660 662 := fun _ hl hu => checked_in_range verified660 hl hu
private theorem verified662 : checkRange 662 2 = true := rfl
private theorem half662 : P199PureRanges.Between (fun i => check i = true) 662 664 := fun _ hl hu => checked_in_range verified662 hl hu
private theorem verified664 : checkRange 664 2 = true := rfl
private theorem half664 : P199PureRanges.Between (fun i => check i = true) 664 666 := fun _ hl hu => checked_in_range verified664 hl hu
private theorem verified666 : checkRange 666 2 = true := rfl
private theorem half666 : P199PureRanges.Between (fun i => check i = true) 666 668 := fun _ hl hu => checked_in_range verified666 hl hu
private theorem verified668 : checkRange 668 2 = true := rfl
private theorem half668 : P199PureRanges.Between (fun i => check i = true) 668 670 := fun _ hl hu => checked_in_range verified668 hl hu
private theorem verified670 : checkRange 670 2 = true := rfl
private theorem half670 : P199PureRanges.Between (fun i => check i = true) 670 672 := fun _ hl hu => checked_in_range verified670 hl hu
theorem block624 : P199PureRanges.Between (fun i => check i = true) 624 672 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half624 (P199PureRanges.join half626 half628)) (P199PureRanges.join half630 (P199PureRanges.join half632 half634))) (P199PureRanges.join (P199PureRanges.join half636 (P199PureRanges.join half638 half640)) (P199PureRanges.join half642 (P199PureRanges.join half644 half646)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half648 (P199PureRanges.join half650 half652)) (P199PureRanges.join half654 (P199PureRanges.join half656 half658))) (P199PureRanges.join (P199PureRanges.join half660 (P199PureRanges.join half662 half664)) (P199PureRanges.join half666 (P199PureRanges.join half668 half670)))))
end P199.FiniteCarry.Pure
