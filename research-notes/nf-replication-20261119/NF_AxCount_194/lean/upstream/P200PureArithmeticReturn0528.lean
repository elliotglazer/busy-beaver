module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified528 : checkRange 528 4 = true := rfl
private theorem half528 : P200PureRanges.Between (fun i => check i = true) 528 532 := fun _ hl hu => checked_in_range verified528 hl hu
private theorem verified532 : checkRange 532 4 = true := rfl
private theorem half532 : P200PureRanges.Between (fun i => check i = true) 532 536 := fun _ hl hu => checked_in_range verified532 hl hu
private theorem verified536 : checkRange 536 4 = true := rfl
private theorem half536 : P200PureRanges.Between (fun i => check i = true) 536 540 := fun _ hl hu => checked_in_range verified536 hl hu
private theorem verified540 : checkRange 540 4 = true := rfl
private theorem half540 : P200PureRanges.Between (fun i => check i = true) 540 544 := fun _ hl hu => checked_in_range verified540 hl hu
private theorem verified544 : checkRange 544 4 = true := rfl
private theorem half544 : P200PureRanges.Between (fun i => check i = true) 544 548 := fun _ hl hu => checked_in_range verified544 hl hu
private theorem verified548 : checkRange 548 4 = true := rfl
private theorem half548 : P200PureRanges.Between (fun i => check i = true) 548 552 := fun _ hl hu => checked_in_range verified548 hl hu
private theorem verified552 : checkRange 552 4 = true := rfl
private theorem half552 : P200PureRanges.Between (fun i => check i = true) 552 556 := fun _ hl hu => checked_in_range verified552 hl hu
private theorem verified556 : checkRange 556 4 = true := rfl
private theorem half556 : P200PureRanges.Between (fun i => check i = true) 556 560 := fun _ hl hu => checked_in_range verified556 hl hu
private theorem verified560 : checkRange 560 4 = true := rfl
private theorem half560 : P200PureRanges.Between (fun i => check i = true) 560 564 := fun _ hl hu => checked_in_range verified560 hl hu
private theorem verified564 : checkRange 564 4 = true := rfl
private theorem half564 : P200PureRanges.Between (fun i => check i = true) 564 568 := fun _ hl hu => checked_in_range verified564 hl hu
private theorem verified568 : checkRange 568 4 = true := rfl
private theorem half568 : P200PureRanges.Between (fun i => check i = true) 568 572 := fun _ hl hu => checked_in_range verified568 hl hu
private theorem verified572 : checkRange 572 4 = true := rfl
private theorem half572 : P200PureRanges.Between (fun i => check i = true) 572 576 := fun _ hl hu => checked_in_range verified572 hl hu
theorem block528 : P200PureRanges.Between (fun i => check i = true) 528 576 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half528 (P200PureRanges.join half532 half536)) (P200PureRanges.join half540 (P200PureRanges.join half544 half548))) (P200PureRanges.join (P200PureRanges.join half552 (P200PureRanges.join half556 half560)) (P200PureRanges.join half564 (P200PureRanges.join half568 half572))))
end P200.ArithmeticReturn.Pure
