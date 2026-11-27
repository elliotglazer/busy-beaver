module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3456 : checkRange 3456 2 = true := rfl
private theorem half3456 : P199PureRanges.Between (fun i => check i = true) 3456 3458 := fun _ hl hu => checked_in_range verified3456 hl hu
private theorem verified3458 : checkRange 3458 2 = true := rfl
private theorem half3458 : P199PureRanges.Between (fun i => check i = true) 3458 3460 := fun _ hl hu => checked_in_range verified3458 hl hu
private theorem verified3460 : checkRange 3460 2 = true := rfl
private theorem half3460 : P199PureRanges.Between (fun i => check i = true) 3460 3462 := fun _ hl hu => checked_in_range verified3460 hl hu
private theorem verified3462 : checkRange 3462 2 = true := rfl
private theorem half3462 : P199PureRanges.Between (fun i => check i = true) 3462 3464 := fun _ hl hu => checked_in_range verified3462 hl hu
private theorem verified3464 : checkRange 3464 2 = true := rfl
private theorem half3464 : P199PureRanges.Between (fun i => check i = true) 3464 3466 := fun _ hl hu => checked_in_range verified3464 hl hu
private theorem verified3466 : checkRange 3466 2 = true := rfl
private theorem half3466 : P199PureRanges.Between (fun i => check i = true) 3466 3468 := fun _ hl hu => checked_in_range verified3466 hl hu
private theorem verified3468 : checkRange 3468 2 = true := rfl
private theorem half3468 : P199PureRanges.Between (fun i => check i = true) 3468 3470 := fun _ hl hu => checked_in_range verified3468 hl hu
private theorem verified3470 : checkRange 3470 2 = true := rfl
private theorem half3470 : P199PureRanges.Between (fun i => check i = true) 3470 3472 := fun _ hl hu => checked_in_range verified3470 hl hu
private theorem verified3472 : checkRange 3472 2 = true := rfl
private theorem half3472 : P199PureRanges.Between (fun i => check i = true) 3472 3474 := fun _ hl hu => checked_in_range verified3472 hl hu
private theorem verified3474 : checkRange 3474 2 = true := rfl
private theorem half3474 : P199PureRanges.Between (fun i => check i = true) 3474 3476 := fun _ hl hu => checked_in_range verified3474 hl hu
private theorem verified3476 : checkRange 3476 2 = true := rfl
private theorem half3476 : P199PureRanges.Between (fun i => check i = true) 3476 3478 := fun _ hl hu => checked_in_range verified3476 hl hu
private theorem verified3478 : checkRange 3478 2 = true := rfl
private theorem half3478 : P199PureRanges.Between (fun i => check i = true) 3478 3480 := fun _ hl hu => checked_in_range verified3478 hl hu
private theorem verified3480 : checkRange 3480 2 = true := rfl
private theorem half3480 : P199PureRanges.Between (fun i => check i = true) 3480 3482 := fun _ hl hu => checked_in_range verified3480 hl hu
private theorem verified3482 : checkRange 3482 2 = true := rfl
private theorem half3482 : P199PureRanges.Between (fun i => check i = true) 3482 3484 := fun _ hl hu => checked_in_range verified3482 hl hu
private theorem verified3484 : checkRange 3484 2 = true := rfl
private theorem half3484 : P199PureRanges.Between (fun i => check i = true) 3484 3486 := fun _ hl hu => checked_in_range verified3484 hl hu
private theorem verified3486 : checkRange 3486 2 = true := rfl
private theorem half3486 : P199PureRanges.Between (fun i => check i = true) 3486 3488 := fun _ hl hu => checked_in_range verified3486 hl hu
private theorem verified3488 : checkRange 3488 2 = true := rfl
private theorem half3488 : P199PureRanges.Between (fun i => check i = true) 3488 3490 := fun _ hl hu => checked_in_range verified3488 hl hu
private theorem verified3490 : checkRange 3490 2 = true := rfl
private theorem half3490 : P199PureRanges.Between (fun i => check i = true) 3490 3492 := fun _ hl hu => checked_in_range verified3490 hl hu
private theorem verified3492 : checkRange 3492 2 = true := rfl
private theorem half3492 : P199PureRanges.Between (fun i => check i = true) 3492 3494 := fun _ hl hu => checked_in_range verified3492 hl hu
private theorem verified3494 : checkRange 3494 2 = true := rfl
private theorem half3494 : P199PureRanges.Between (fun i => check i = true) 3494 3496 := fun _ hl hu => checked_in_range verified3494 hl hu
private theorem verified3496 : checkRange 3496 2 = true := rfl
private theorem half3496 : P199PureRanges.Between (fun i => check i = true) 3496 3498 := fun _ hl hu => checked_in_range verified3496 hl hu
private theorem verified3498 : checkRange 3498 2 = true := rfl
private theorem half3498 : P199PureRanges.Between (fun i => check i = true) 3498 3500 := fun _ hl hu => checked_in_range verified3498 hl hu
private theorem verified3500 : checkRange 3500 2 = true := rfl
private theorem half3500 : P199PureRanges.Between (fun i => check i = true) 3500 3502 := fun _ hl hu => checked_in_range verified3500 hl hu
private theorem verified3502 : checkRange 3502 2 = true := rfl
private theorem half3502 : P199PureRanges.Between (fun i => check i = true) 3502 3504 := fun _ hl hu => checked_in_range verified3502 hl hu
theorem block3456 : P199PureRanges.Between (fun i => check i = true) 3456 3504 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3456 (P199PureRanges.join half3458 half3460)) (P199PureRanges.join half3462 (P199PureRanges.join half3464 half3466))) (P199PureRanges.join (P199PureRanges.join half3468 (P199PureRanges.join half3470 half3472)) (P199PureRanges.join half3474 (P199PureRanges.join half3476 half3478)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3480 (P199PureRanges.join half3482 half3484)) (P199PureRanges.join half3486 (P199PureRanges.join half3488 half3490))) (P199PureRanges.join (P199PureRanges.join half3492 (P199PureRanges.join half3494 half3496)) (P199PureRanges.join half3498 (P199PureRanges.join half3500 half3502)))))
end P199.FiniteCarry.Pure
