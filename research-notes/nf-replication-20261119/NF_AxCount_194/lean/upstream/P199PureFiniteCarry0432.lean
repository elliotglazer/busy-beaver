module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified432 : checkRange 432 2 = true := rfl
private theorem half432 : P199PureRanges.Between (fun i => check i = true) 432 434 := fun _ hl hu => checked_in_range verified432 hl hu
private theorem verified434 : checkRange 434 2 = true := rfl
private theorem half434 : P199PureRanges.Between (fun i => check i = true) 434 436 := fun _ hl hu => checked_in_range verified434 hl hu
private theorem verified436 : checkRange 436 2 = true := rfl
private theorem half436 : P199PureRanges.Between (fun i => check i = true) 436 438 := fun _ hl hu => checked_in_range verified436 hl hu
private theorem verified438 : checkRange 438 2 = true := rfl
private theorem half438 : P199PureRanges.Between (fun i => check i = true) 438 440 := fun _ hl hu => checked_in_range verified438 hl hu
private theorem verified440 : checkRange 440 2 = true := rfl
private theorem half440 : P199PureRanges.Between (fun i => check i = true) 440 442 := fun _ hl hu => checked_in_range verified440 hl hu
private theorem verified442 : checkRange 442 2 = true := rfl
private theorem half442 : P199PureRanges.Between (fun i => check i = true) 442 444 := fun _ hl hu => checked_in_range verified442 hl hu
private theorem verified444 : checkRange 444 2 = true := rfl
private theorem half444 : P199PureRanges.Between (fun i => check i = true) 444 446 := fun _ hl hu => checked_in_range verified444 hl hu
private theorem verified446 : checkRange 446 2 = true := rfl
private theorem half446 : P199PureRanges.Between (fun i => check i = true) 446 448 := fun _ hl hu => checked_in_range verified446 hl hu
private theorem verified448 : checkRange 448 2 = true := rfl
private theorem half448 : P199PureRanges.Between (fun i => check i = true) 448 450 := fun _ hl hu => checked_in_range verified448 hl hu
private theorem verified450 : checkRange 450 2 = true := rfl
private theorem half450 : P199PureRanges.Between (fun i => check i = true) 450 452 := fun _ hl hu => checked_in_range verified450 hl hu
private theorem verified452 : checkRange 452 2 = true := rfl
private theorem half452 : P199PureRanges.Between (fun i => check i = true) 452 454 := fun _ hl hu => checked_in_range verified452 hl hu
private theorem verified454 : checkRange 454 2 = true := rfl
private theorem half454 : P199PureRanges.Between (fun i => check i = true) 454 456 := fun _ hl hu => checked_in_range verified454 hl hu
private theorem verified456 : checkRange 456 2 = true := rfl
private theorem half456 : P199PureRanges.Between (fun i => check i = true) 456 458 := fun _ hl hu => checked_in_range verified456 hl hu
private theorem verified458 : checkRange 458 2 = true := rfl
private theorem half458 : P199PureRanges.Between (fun i => check i = true) 458 460 := fun _ hl hu => checked_in_range verified458 hl hu
private theorem verified460 : checkRange 460 2 = true := rfl
private theorem half460 : P199PureRanges.Between (fun i => check i = true) 460 462 := fun _ hl hu => checked_in_range verified460 hl hu
private theorem verified462 : checkRange 462 2 = true := rfl
private theorem half462 : P199PureRanges.Between (fun i => check i = true) 462 464 := fun _ hl hu => checked_in_range verified462 hl hu
private theorem verified464 : checkRange 464 2 = true := rfl
private theorem half464 : P199PureRanges.Between (fun i => check i = true) 464 466 := fun _ hl hu => checked_in_range verified464 hl hu
private theorem verified466 : checkRange 466 2 = true := rfl
private theorem half466 : P199PureRanges.Between (fun i => check i = true) 466 468 := fun _ hl hu => checked_in_range verified466 hl hu
private theorem verified468 : checkRange 468 2 = true := rfl
private theorem half468 : P199PureRanges.Between (fun i => check i = true) 468 470 := fun _ hl hu => checked_in_range verified468 hl hu
private theorem verified470 : checkRange 470 2 = true := rfl
private theorem half470 : P199PureRanges.Between (fun i => check i = true) 470 472 := fun _ hl hu => checked_in_range verified470 hl hu
private theorem verified472 : checkRange 472 2 = true := rfl
private theorem half472 : P199PureRanges.Between (fun i => check i = true) 472 474 := fun _ hl hu => checked_in_range verified472 hl hu
private theorem verified474 : checkRange 474 2 = true := rfl
private theorem half474 : P199PureRanges.Between (fun i => check i = true) 474 476 := fun _ hl hu => checked_in_range verified474 hl hu
private theorem verified476 : checkRange 476 2 = true := rfl
private theorem half476 : P199PureRanges.Between (fun i => check i = true) 476 478 := fun _ hl hu => checked_in_range verified476 hl hu
private theorem verified478 : checkRange 478 2 = true := rfl
private theorem half478 : P199PureRanges.Between (fun i => check i = true) 478 480 := fun _ hl hu => checked_in_range verified478 hl hu
theorem block432 : P199PureRanges.Between (fun i => check i = true) 432 480 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half432 (P199PureRanges.join half434 half436)) (P199PureRanges.join half438 (P199PureRanges.join half440 half442))) (P199PureRanges.join (P199PureRanges.join half444 (P199PureRanges.join half446 half448)) (P199PureRanges.join half450 (P199PureRanges.join half452 half454)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half456 (P199PureRanges.join half458 half460)) (P199PureRanges.join half462 (P199PureRanges.join half464 half466))) (P199PureRanges.join (P199PureRanges.join half468 (P199PureRanges.join half470 half472)) (P199PureRanges.join half474 (P199PureRanges.join half476 half478)))))
end P199.FiniteCarry.Pure
