module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified528 : checkRange 528 2 = true := rfl
private theorem half528 : P199PureRanges.Between (fun i => check i = true) 528 530 := fun _ hl hu => checked_in_range verified528 hl hu
private theorem verified530 : checkRange 530 2 = true := rfl
private theorem half530 : P199PureRanges.Between (fun i => check i = true) 530 532 := fun _ hl hu => checked_in_range verified530 hl hu
private theorem verified532 : checkRange 532 2 = true := rfl
private theorem half532 : P199PureRanges.Between (fun i => check i = true) 532 534 := fun _ hl hu => checked_in_range verified532 hl hu
private theorem verified534 : checkRange 534 2 = true := rfl
private theorem half534 : P199PureRanges.Between (fun i => check i = true) 534 536 := fun _ hl hu => checked_in_range verified534 hl hu
private theorem verified536 : checkRange 536 2 = true := rfl
private theorem half536 : P199PureRanges.Between (fun i => check i = true) 536 538 := fun _ hl hu => checked_in_range verified536 hl hu
private theorem verified538 : checkRange 538 2 = true := rfl
private theorem half538 : P199PureRanges.Between (fun i => check i = true) 538 540 := fun _ hl hu => checked_in_range verified538 hl hu
private theorem verified540 : checkRange 540 2 = true := rfl
private theorem half540 : P199PureRanges.Between (fun i => check i = true) 540 542 := fun _ hl hu => checked_in_range verified540 hl hu
private theorem verified542 : checkRange 542 2 = true := rfl
private theorem half542 : P199PureRanges.Between (fun i => check i = true) 542 544 := fun _ hl hu => checked_in_range verified542 hl hu
private theorem verified544 : checkRange 544 2 = true := rfl
private theorem half544 : P199PureRanges.Between (fun i => check i = true) 544 546 := fun _ hl hu => checked_in_range verified544 hl hu
private theorem verified546 : checkRange 546 2 = true := rfl
private theorem half546 : P199PureRanges.Between (fun i => check i = true) 546 548 := fun _ hl hu => checked_in_range verified546 hl hu
private theorem verified548 : checkRange 548 2 = true := rfl
private theorem half548 : P199PureRanges.Between (fun i => check i = true) 548 550 := fun _ hl hu => checked_in_range verified548 hl hu
private theorem verified550 : checkRange 550 2 = true := rfl
private theorem half550 : P199PureRanges.Between (fun i => check i = true) 550 552 := fun _ hl hu => checked_in_range verified550 hl hu
private theorem verified552 : checkRange 552 2 = true := rfl
private theorem half552 : P199PureRanges.Between (fun i => check i = true) 552 554 := fun _ hl hu => checked_in_range verified552 hl hu
private theorem verified554 : checkRange 554 2 = true := rfl
private theorem half554 : P199PureRanges.Between (fun i => check i = true) 554 556 := fun _ hl hu => checked_in_range verified554 hl hu
private theorem verified556 : checkRange 556 2 = true := rfl
private theorem half556 : P199PureRanges.Between (fun i => check i = true) 556 558 := fun _ hl hu => checked_in_range verified556 hl hu
private theorem verified558 : checkRange 558 2 = true := rfl
private theorem half558 : P199PureRanges.Between (fun i => check i = true) 558 560 := fun _ hl hu => checked_in_range verified558 hl hu
private theorem verified560 : checkRange 560 2 = true := rfl
private theorem half560 : P199PureRanges.Between (fun i => check i = true) 560 562 := fun _ hl hu => checked_in_range verified560 hl hu
private theorem verified562 : checkRange 562 2 = true := rfl
private theorem half562 : P199PureRanges.Between (fun i => check i = true) 562 564 := fun _ hl hu => checked_in_range verified562 hl hu
private theorem verified564 : checkRange 564 2 = true := rfl
private theorem half564 : P199PureRanges.Between (fun i => check i = true) 564 566 := fun _ hl hu => checked_in_range verified564 hl hu
private theorem verified566 : checkRange 566 2 = true := rfl
private theorem half566 : P199PureRanges.Between (fun i => check i = true) 566 568 := fun _ hl hu => checked_in_range verified566 hl hu
private theorem verified568 : checkRange 568 2 = true := rfl
private theorem half568 : P199PureRanges.Between (fun i => check i = true) 568 570 := fun _ hl hu => checked_in_range verified568 hl hu
private theorem verified570 : checkRange 570 2 = true := rfl
private theorem half570 : P199PureRanges.Between (fun i => check i = true) 570 572 := fun _ hl hu => checked_in_range verified570 hl hu
private theorem verified572 : checkRange 572 2 = true := rfl
private theorem half572 : P199PureRanges.Between (fun i => check i = true) 572 574 := fun _ hl hu => checked_in_range verified572 hl hu
private theorem verified574 : checkRange 574 2 = true := rfl
private theorem half574 : P199PureRanges.Between (fun i => check i = true) 574 576 := fun _ hl hu => checked_in_range verified574 hl hu
theorem block528 : P199PureRanges.Between (fun i => check i = true) 528 576 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half528 (P199PureRanges.join half530 half532)) (P199PureRanges.join half534 (P199PureRanges.join half536 half538))) (P199PureRanges.join (P199PureRanges.join half540 (P199PureRanges.join half542 half544)) (P199PureRanges.join half546 (P199PureRanges.join half548 half550)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half552 (P199PureRanges.join half554 half556)) (P199PureRanges.join half558 (P199PureRanges.join half560 half562))) (P199PureRanges.join (P199PureRanges.join half564 (P199PureRanges.join half566 half568)) (P199PureRanges.join half570 (P199PureRanges.join half572 half574)))))
end P199.FiniteCarry.Pure
