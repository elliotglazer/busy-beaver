module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified576 : checkRange 576 2 = true := rfl
private theorem half576 : P199PureRanges.Between (fun i => check i = true) 576 578 := fun _ hl hu => checked_in_range verified576 hl hu
private theorem verified578 : checkRange 578 2 = true := rfl
private theorem half578 : P199PureRanges.Between (fun i => check i = true) 578 580 := fun _ hl hu => checked_in_range verified578 hl hu
private theorem verified580 : checkRange 580 2 = true := rfl
private theorem half580 : P199PureRanges.Between (fun i => check i = true) 580 582 := fun _ hl hu => checked_in_range verified580 hl hu
private theorem verified582 : checkRange 582 2 = true := rfl
private theorem half582 : P199PureRanges.Between (fun i => check i = true) 582 584 := fun _ hl hu => checked_in_range verified582 hl hu
private theorem verified584 : checkRange 584 2 = true := rfl
private theorem half584 : P199PureRanges.Between (fun i => check i = true) 584 586 := fun _ hl hu => checked_in_range verified584 hl hu
private theorem verified586 : checkRange 586 2 = true := rfl
private theorem half586 : P199PureRanges.Between (fun i => check i = true) 586 588 := fun _ hl hu => checked_in_range verified586 hl hu
private theorem verified588 : checkRange 588 2 = true := rfl
private theorem half588 : P199PureRanges.Between (fun i => check i = true) 588 590 := fun _ hl hu => checked_in_range verified588 hl hu
private theorem verified590 : checkRange 590 2 = true := rfl
private theorem half590 : P199PureRanges.Between (fun i => check i = true) 590 592 := fun _ hl hu => checked_in_range verified590 hl hu
private theorem verified592 : checkRange 592 2 = true := rfl
private theorem half592 : P199PureRanges.Between (fun i => check i = true) 592 594 := fun _ hl hu => checked_in_range verified592 hl hu
private theorem verified594 : checkRange 594 2 = true := rfl
private theorem half594 : P199PureRanges.Between (fun i => check i = true) 594 596 := fun _ hl hu => checked_in_range verified594 hl hu
private theorem verified596 : checkRange 596 2 = true := rfl
private theorem half596 : P199PureRanges.Between (fun i => check i = true) 596 598 := fun _ hl hu => checked_in_range verified596 hl hu
private theorem verified598 : checkRange 598 2 = true := rfl
private theorem half598 : P199PureRanges.Between (fun i => check i = true) 598 600 := fun _ hl hu => checked_in_range verified598 hl hu
private theorem verified600 : checkRange 600 2 = true := rfl
private theorem half600 : P199PureRanges.Between (fun i => check i = true) 600 602 := fun _ hl hu => checked_in_range verified600 hl hu
private theorem verified602 : checkRange 602 2 = true := rfl
private theorem half602 : P199PureRanges.Between (fun i => check i = true) 602 604 := fun _ hl hu => checked_in_range verified602 hl hu
private theorem verified604 : checkRange 604 2 = true := rfl
private theorem half604 : P199PureRanges.Between (fun i => check i = true) 604 606 := fun _ hl hu => checked_in_range verified604 hl hu
private theorem verified606 : checkRange 606 2 = true := rfl
private theorem half606 : P199PureRanges.Between (fun i => check i = true) 606 608 := fun _ hl hu => checked_in_range verified606 hl hu
private theorem verified608 : checkRange 608 2 = true := rfl
private theorem half608 : P199PureRanges.Between (fun i => check i = true) 608 610 := fun _ hl hu => checked_in_range verified608 hl hu
private theorem verified610 : checkRange 610 2 = true := rfl
private theorem half610 : P199PureRanges.Between (fun i => check i = true) 610 612 := fun _ hl hu => checked_in_range verified610 hl hu
private theorem verified612 : checkRange 612 2 = true := rfl
private theorem half612 : P199PureRanges.Between (fun i => check i = true) 612 614 := fun _ hl hu => checked_in_range verified612 hl hu
private theorem verified614 : checkRange 614 2 = true := rfl
private theorem half614 : P199PureRanges.Between (fun i => check i = true) 614 616 := fun _ hl hu => checked_in_range verified614 hl hu
private theorem verified616 : checkRange 616 2 = true := rfl
private theorem half616 : P199PureRanges.Between (fun i => check i = true) 616 618 := fun _ hl hu => checked_in_range verified616 hl hu
private theorem verified618 : checkRange 618 2 = true := rfl
private theorem half618 : P199PureRanges.Between (fun i => check i = true) 618 620 := fun _ hl hu => checked_in_range verified618 hl hu
private theorem verified620 : checkRange 620 2 = true := rfl
private theorem half620 : P199PureRanges.Between (fun i => check i = true) 620 622 := fun _ hl hu => checked_in_range verified620 hl hu
private theorem verified622 : checkRange 622 2 = true := rfl
private theorem half622 : P199PureRanges.Between (fun i => check i = true) 622 624 := fun _ hl hu => checked_in_range verified622 hl hu
theorem block576 : P199PureRanges.Between (fun i => check i = true) 576 624 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half576 (P199PureRanges.join half578 half580)) (P199PureRanges.join half582 (P199PureRanges.join half584 half586))) (P199PureRanges.join (P199PureRanges.join half588 (P199PureRanges.join half590 half592)) (P199PureRanges.join half594 (P199PureRanges.join half596 half598)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half600 (P199PureRanges.join half602 half604)) (P199PureRanges.join half606 (P199PureRanges.join half608 half610))) (P199PureRanges.join (P199PureRanges.join half612 (P199PureRanges.join half614 half616)) (P199PureRanges.join half618 (P199PureRanges.join half620 half622)))))
end P199.FiniteCarry.Pure
