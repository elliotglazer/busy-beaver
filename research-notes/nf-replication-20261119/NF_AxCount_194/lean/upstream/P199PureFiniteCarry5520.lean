module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5520 : checkRange 5520 2 = true := rfl
private theorem half5520 : P199PureRanges.Between (fun i => check i = true) 5520 5522 := fun _ hl hu => checked_in_range verified5520 hl hu
private theorem verified5522 : checkRange 5522 2 = true := rfl
private theorem half5522 : P199PureRanges.Between (fun i => check i = true) 5522 5524 := fun _ hl hu => checked_in_range verified5522 hl hu
private theorem verified5524 : checkRange 5524 2 = true := rfl
private theorem half5524 : P199PureRanges.Between (fun i => check i = true) 5524 5526 := fun _ hl hu => checked_in_range verified5524 hl hu
private theorem verified5526 : checkRange 5526 2 = true := rfl
private theorem half5526 : P199PureRanges.Between (fun i => check i = true) 5526 5528 := fun _ hl hu => checked_in_range verified5526 hl hu
private theorem verified5528 : checkRange 5528 2 = true := rfl
private theorem half5528 : P199PureRanges.Between (fun i => check i = true) 5528 5530 := fun _ hl hu => checked_in_range verified5528 hl hu
private theorem verified5530 : checkRange 5530 2 = true := rfl
private theorem half5530 : P199PureRanges.Between (fun i => check i = true) 5530 5532 := fun _ hl hu => checked_in_range verified5530 hl hu
private theorem verified5532 : checkRange 5532 2 = true := rfl
private theorem half5532 : P199PureRanges.Between (fun i => check i = true) 5532 5534 := fun _ hl hu => checked_in_range verified5532 hl hu
private theorem verified5534 : checkRange 5534 2 = true := rfl
private theorem half5534 : P199PureRanges.Between (fun i => check i = true) 5534 5536 := fun _ hl hu => checked_in_range verified5534 hl hu
private theorem verified5536 : checkRange 5536 2 = true := rfl
private theorem half5536 : P199PureRanges.Between (fun i => check i = true) 5536 5538 := fun _ hl hu => checked_in_range verified5536 hl hu
private theorem verified5538 : checkRange 5538 2 = true := rfl
private theorem half5538 : P199PureRanges.Between (fun i => check i = true) 5538 5540 := fun _ hl hu => checked_in_range verified5538 hl hu
private theorem verified5540 : checkRange 5540 2 = true := rfl
private theorem half5540 : P199PureRanges.Between (fun i => check i = true) 5540 5542 := fun _ hl hu => checked_in_range verified5540 hl hu
private theorem verified5542 : checkRange 5542 2 = true := rfl
private theorem half5542 : P199PureRanges.Between (fun i => check i = true) 5542 5544 := fun _ hl hu => checked_in_range verified5542 hl hu
private theorem verified5544 : checkRange 5544 2 = true := rfl
private theorem half5544 : P199PureRanges.Between (fun i => check i = true) 5544 5546 := fun _ hl hu => checked_in_range verified5544 hl hu
private theorem verified5546 : checkRange 5546 2 = true := rfl
private theorem half5546 : P199PureRanges.Between (fun i => check i = true) 5546 5548 := fun _ hl hu => checked_in_range verified5546 hl hu
private theorem verified5548 : checkRange 5548 2 = true := rfl
private theorem half5548 : P199PureRanges.Between (fun i => check i = true) 5548 5550 := fun _ hl hu => checked_in_range verified5548 hl hu
private theorem verified5550 : checkRange 5550 2 = true := rfl
private theorem half5550 : P199PureRanges.Between (fun i => check i = true) 5550 5552 := fun _ hl hu => checked_in_range verified5550 hl hu
private theorem verified5552 : checkRange 5552 2 = true := rfl
private theorem half5552 : P199PureRanges.Between (fun i => check i = true) 5552 5554 := fun _ hl hu => checked_in_range verified5552 hl hu
private theorem verified5554 : checkRange 5554 2 = true := rfl
private theorem half5554 : P199PureRanges.Between (fun i => check i = true) 5554 5556 := fun _ hl hu => checked_in_range verified5554 hl hu
private theorem verified5556 : checkRange 5556 2 = true := rfl
private theorem half5556 : P199PureRanges.Between (fun i => check i = true) 5556 5558 := fun _ hl hu => checked_in_range verified5556 hl hu
private theorem verified5558 : checkRange 5558 2 = true := rfl
private theorem half5558 : P199PureRanges.Between (fun i => check i = true) 5558 5560 := fun _ hl hu => checked_in_range verified5558 hl hu
private theorem verified5560 : checkRange 5560 2 = true := rfl
private theorem half5560 : P199PureRanges.Between (fun i => check i = true) 5560 5562 := fun _ hl hu => checked_in_range verified5560 hl hu
private theorem verified5562 : checkRange 5562 2 = true := rfl
private theorem half5562 : P199PureRanges.Between (fun i => check i = true) 5562 5564 := fun _ hl hu => checked_in_range verified5562 hl hu
private theorem verified5564 : checkRange 5564 2 = true := rfl
private theorem half5564 : P199PureRanges.Between (fun i => check i = true) 5564 5566 := fun _ hl hu => checked_in_range verified5564 hl hu
private theorem verified5566 : checkRange 5566 2 = true := rfl
private theorem half5566 : P199PureRanges.Between (fun i => check i = true) 5566 5568 := fun _ hl hu => checked_in_range verified5566 hl hu
theorem block5520 : P199PureRanges.Between (fun i => check i = true) 5520 5568 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5520 (P199PureRanges.join half5522 half5524)) (P199PureRanges.join half5526 (P199PureRanges.join half5528 half5530))) (P199PureRanges.join (P199PureRanges.join half5532 (P199PureRanges.join half5534 half5536)) (P199PureRanges.join half5538 (P199PureRanges.join half5540 half5542)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5544 (P199PureRanges.join half5546 half5548)) (P199PureRanges.join half5550 (P199PureRanges.join half5552 half5554))) (P199PureRanges.join (P199PureRanges.join half5556 (P199PureRanges.join half5558 half5560)) (P199PureRanges.join half5562 (P199PureRanges.join half5564 half5566)))))
end P199.FiniteCarry.Pure
