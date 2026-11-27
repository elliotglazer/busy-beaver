module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified480 : checkRange 480 2 = true := rfl
private theorem half480 : P199PureRanges.Between (fun i => check i = true) 480 482 := fun _ hl hu => checked_in_range verified480 hl hu
private theorem verified482 : checkRange 482 2 = true := rfl
private theorem half482 : P199PureRanges.Between (fun i => check i = true) 482 484 := fun _ hl hu => checked_in_range verified482 hl hu
private theorem verified484 : checkRange 484 2 = true := rfl
private theorem half484 : P199PureRanges.Between (fun i => check i = true) 484 486 := fun _ hl hu => checked_in_range verified484 hl hu
private theorem verified486 : checkRange 486 2 = true := rfl
private theorem half486 : P199PureRanges.Between (fun i => check i = true) 486 488 := fun _ hl hu => checked_in_range verified486 hl hu
private theorem verified488 : checkRange 488 2 = true := rfl
private theorem half488 : P199PureRanges.Between (fun i => check i = true) 488 490 := fun _ hl hu => checked_in_range verified488 hl hu
private theorem verified490 : checkRange 490 2 = true := rfl
private theorem half490 : P199PureRanges.Between (fun i => check i = true) 490 492 := fun _ hl hu => checked_in_range verified490 hl hu
private theorem verified492 : checkRange 492 2 = true := rfl
private theorem half492 : P199PureRanges.Between (fun i => check i = true) 492 494 := fun _ hl hu => checked_in_range verified492 hl hu
private theorem verified494 : checkRange 494 2 = true := rfl
private theorem half494 : P199PureRanges.Between (fun i => check i = true) 494 496 := fun _ hl hu => checked_in_range verified494 hl hu
private theorem verified496 : checkRange 496 2 = true := rfl
private theorem half496 : P199PureRanges.Between (fun i => check i = true) 496 498 := fun _ hl hu => checked_in_range verified496 hl hu
private theorem verified498 : checkRange 498 2 = true := rfl
private theorem half498 : P199PureRanges.Between (fun i => check i = true) 498 500 := fun _ hl hu => checked_in_range verified498 hl hu
private theorem verified500 : checkRange 500 2 = true := rfl
private theorem half500 : P199PureRanges.Between (fun i => check i = true) 500 502 := fun _ hl hu => checked_in_range verified500 hl hu
private theorem verified502 : checkRange 502 2 = true := rfl
private theorem half502 : P199PureRanges.Between (fun i => check i = true) 502 504 := fun _ hl hu => checked_in_range verified502 hl hu
private theorem verified504 : checkRange 504 2 = true := rfl
private theorem half504 : P199PureRanges.Between (fun i => check i = true) 504 506 := fun _ hl hu => checked_in_range verified504 hl hu
private theorem verified506 : checkRange 506 2 = true := rfl
private theorem half506 : P199PureRanges.Between (fun i => check i = true) 506 508 := fun _ hl hu => checked_in_range verified506 hl hu
private theorem verified508 : checkRange 508 2 = true := rfl
private theorem half508 : P199PureRanges.Between (fun i => check i = true) 508 510 := fun _ hl hu => checked_in_range verified508 hl hu
private theorem verified510 : checkRange 510 2 = true := rfl
private theorem half510 : P199PureRanges.Between (fun i => check i = true) 510 512 := fun _ hl hu => checked_in_range verified510 hl hu
private theorem verified512 : checkRange 512 2 = true := rfl
private theorem half512 : P199PureRanges.Between (fun i => check i = true) 512 514 := fun _ hl hu => checked_in_range verified512 hl hu
private theorem verified514 : checkRange 514 2 = true := rfl
private theorem half514 : P199PureRanges.Between (fun i => check i = true) 514 516 := fun _ hl hu => checked_in_range verified514 hl hu
private theorem verified516 : checkRange 516 2 = true := rfl
private theorem half516 : P199PureRanges.Between (fun i => check i = true) 516 518 := fun _ hl hu => checked_in_range verified516 hl hu
private theorem verified518 : checkRange 518 2 = true := rfl
private theorem half518 : P199PureRanges.Between (fun i => check i = true) 518 520 := fun _ hl hu => checked_in_range verified518 hl hu
private theorem verified520 : checkRange 520 2 = true := rfl
private theorem half520 : P199PureRanges.Between (fun i => check i = true) 520 522 := fun _ hl hu => checked_in_range verified520 hl hu
private theorem verified522 : checkRange 522 2 = true := rfl
private theorem half522 : P199PureRanges.Between (fun i => check i = true) 522 524 := fun _ hl hu => checked_in_range verified522 hl hu
private theorem verified524 : checkRange 524 2 = true := rfl
private theorem half524 : P199PureRanges.Between (fun i => check i = true) 524 526 := fun _ hl hu => checked_in_range verified524 hl hu
private theorem verified526 : checkRange 526 2 = true := rfl
private theorem half526 : P199PureRanges.Between (fun i => check i = true) 526 528 := fun _ hl hu => checked_in_range verified526 hl hu
theorem block480 : P199PureRanges.Between (fun i => check i = true) 480 528 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half480 (P199PureRanges.join half482 half484)) (P199PureRanges.join half486 (P199PureRanges.join half488 half490))) (P199PureRanges.join (P199PureRanges.join half492 (P199PureRanges.join half494 half496)) (P199PureRanges.join half498 (P199PureRanges.join half500 half502)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half504 (P199PureRanges.join half506 half508)) (P199PureRanges.join half510 (P199PureRanges.join half512 half514))) (P199PureRanges.join (P199PureRanges.join half516 (P199PureRanges.join half518 half520)) (P199PureRanges.join half522 (P199PureRanges.join half524 half526)))))
end P199.FiniteCarry.Pure
