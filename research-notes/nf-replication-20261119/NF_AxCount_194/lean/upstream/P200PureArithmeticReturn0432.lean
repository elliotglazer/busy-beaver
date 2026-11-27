module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified432 : checkRange 432 4 = true := rfl
private theorem half432 : P200PureRanges.Between (fun i => check i = true) 432 436 := fun _ hl hu => checked_in_range verified432 hl hu
private theorem verified436 : checkRange 436 4 = true := rfl
private theorem half436 : P200PureRanges.Between (fun i => check i = true) 436 440 := fun _ hl hu => checked_in_range verified436 hl hu
private theorem verified440 : checkRange 440 4 = true := rfl
private theorem half440 : P200PureRanges.Between (fun i => check i = true) 440 444 := fun _ hl hu => checked_in_range verified440 hl hu
private theorem verified444 : checkRange 444 4 = true := rfl
private theorem half444 : P200PureRanges.Between (fun i => check i = true) 444 448 := fun _ hl hu => checked_in_range verified444 hl hu
private theorem verified448 : checkRange 448 4 = true := rfl
private theorem half448 : P200PureRanges.Between (fun i => check i = true) 448 452 := fun _ hl hu => checked_in_range verified448 hl hu
private theorem verified452 : checkRange 452 4 = true := rfl
private theorem half452 : P200PureRanges.Between (fun i => check i = true) 452 456 := fun _ hl hu => checked_in_range verified452 hl hu
private theorem verified456 : checkRange 456 4 = true := rfl
private theorem half456 : P200PureRanges.Between (fun i => check i = true) 456 460 := fun _ hl hu => checked_in_range verified456 hl hu
private theorem verified460 : checkRange 460 4 = true := rfl
private theorem half460 : P200PureRanges.Between (fun i => check i = true) 460 464 := fun _ hl hu => checked_in_range verified460 hl hu
private theorem verified464 : checkRange 464 4 = true := rfl
private theorem half464 : P200PureRanges.Between (fun i => check i = true) 464 468 := fun _ hl hu => checked_in_range verified464 hl hu
private theorem verified468 : checkRange 468 4 = true := rfl
private theorem half468 : P200PureRanges.Between (fun i => check i = true) 468 472 := fun _ hl hu => checked_in_range verified468 hl hu
private theorem verified472 : checkRange 472 4 = true := rfl
private theorem half472 : P200PureRanges.Between (fun i => check i = true) 472 476 := fun _ hl hu => checked_in_range verified472 hl hu
private theorem verified476 : checkRange 476 4 = true := rfl
private theorem half476 : P200PureRanges.Between (fun i => check i = true) 476 480 := fun _ hl hu => checked_in_range verified476 hl hu
theorem block432 : P200PureRanges.Between (fun i => check i = true) 432 480 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half432 (P200PureRanges.join half436 half440)) (P200PureRanges.join half444 (P200PureRanges.join half448 half452))) (P200PureRanges.join (P200PureRanges.join half456 (P200PureRanges.join half460 half464)) (P200PureRanges.join half468 (P200PureRanges.join half472 half476))))
end P200.ArithmeticReturn.Pure
