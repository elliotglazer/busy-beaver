module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified576 : checkRange 576 4 = true := rfl
private theorem half576 : P200PureRanges.Between (fun i => check i = true) 576 580 := fun _ hl hu => checked_in_range verified576 hl hu
private theorem verified580 : checkRange 580 4 = true := rfl
private theorem half580 : P200PureRanges.Between (fun i => check i = true) 580 584 := fun _ hl hu => checked_in_range verified580 hl hu
private theorem verified584 : checkRange 584 4 = true := rfl
private theorem half584 : P200PureRanges.Between (fun i => check i = true) 584 588 := fun _ hl hu => checked_in_range verified584 hl hu
private theorem verified588 : checkRange 588 4 = true := rfl
private theorem half588 : P200PureRanges.Between (fun i => check i = true) 588 592 := fun _ hl hu => checked_in_range verified588 hl hu
private theorem verified592 : checkRange 592 4 = true := rfl
private theorem half592 : P200PureRanges.Between (fun i => check i = true) 592 596 := fun _ hl hu => checked_in_range verified592 hl hu
private theorem verified596 : checkRange 596 4 = true := rfl
private theorem half596 : P200PureRanges.Between (fun i => check i = true) 596 600 := fun _ hl hu => checked_in_range verified596 hl hu
private theorem verified600 : checkRange 600 4 = true := rfl
private theorem half600 : P200PureRanges.Between (fun i => check i = true) 600 604 := fun _ hl hu => checked_in_range verified600 hl hu
private theorem verified604 : checkRange 604 4 = true := rfl
private theorem half604 : P200PureRanges.Between (fun i => check i = true) 604 608 := fun _ hl hu => checked_in_range verified604 hl hu
private theorem verified608 : checkRange 608 4 = true := rfl
private theorem half608 : P200PureRanges.Between (fun i => check i = true) 608 612 := fun _ hl hu => checked_in_range verified608 hl hu
private theorem verified612 : checkRange 612 4 = true := rfl
private theorem half612 : P200PureRanges.Between (fun i => check i = true) 612 616 := fun _ hl hu => checked_in_range verified612 hl hu
private theorem verified616 : checkRange 616 4 = true := rfl
private theorem half616 : P200PureRanges.Between (fun i => check i = true) 616 620 := fun _ hl hu => checked_in_range verified616 hl hu
private theorem verified620 : checkRange 620 4 = true := rfl
private theorem half620 : P200PureRanges.Between (fun i => check i = true) 620 624 := fun _ hl hu => checked_in_range verified620 hl hu
theorem block576 : P200PureRanges.Between (fun i => check i = true) 576 624 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half576 (P200PureRanges.join half580 half584)) (P200PureRanges.join half588 (P200PureRanges.join half592 half596))) (P200PureRanges.join (P200PureRanges.join half600 (P200PureRanges.join half604 half608)) (P200PureRanges.join half612 (P200PureRanges.join half616 half620))))
end P200.ArithmeticReturn.Pure
