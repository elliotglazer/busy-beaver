module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2448 : checkRange 2448 4 = true := rfl
private theorem half2448 : P199PureRanges.Between (fun i => check i = true) 2448 2452 := fun _ hl hu => checked_in_range verified2448 hl hu
private theorem verified2452 : checkRange 2452 4 = true := rfl
private theorem half2452 : P199PureRanges.Between (fun i => check i = true) 2452 2456 := fun _ hl hu => checked_in_range verified2452 hl hu
private theorem verified2456 : checkRange 2456 4 = true := rfl
private theorem half2456 : P199PureRanges.Between (fun i => check i = true) 2456 2460 := fun _ hl hu => checked_in_range verified2456 hl hu
private theorem verified2460 : checkRange 2460 4 = true := rfl
private theorem half2460 : P199PureRanges.Between (fun i => check i = true) 2460 2464 := fun _ hl hu => checked_in_range verified2460 hl hu
private theorem verified2464 : checkRange 2464 4 = true := rfl
private theorem half2464 : P199PureRanges.Between (fun i => check i = true) 2464 2468 := fun _ hl hu => checked_in_range verified2464 hl hu
private theorem verified2468 : checkRange 2468 4 = true := rfl
private theorem half2468 : P199PureRanges.Between (fun i => check i = true) 2468 2472 := fun _ hl hu => checked_in_range verified2468 hl hu
private theorem verified2472 : checkRange 2472 4 = true := rfl
private theorem half2472 : P199PureRanges.Between (fun i => check i = true) 2472 2476 := fun _ hl hu => checked_in_range verified2472 hl hu
private theorem verified2476 : checkRange 2476 4 = true := rfl
private theorem half2476 : P199PureRanges.Between (fun i => check i = true) 2476 2480 := fun _ hl hu => checked_in_range verified2476 hl hu
private theorem verified2480 : checkRange 2480 4 = true := rfl
private theorem half2480 : P199PureRanges.Between (fun i => check i = true) 2480 2484 := fun _ hl hu => checked_in_range verified2480 hl hu
private theorem verified2484 : checkRange 2484 4 = true := rfl
private theorem half2484 : P199PureRanges.Between (fun i => check i = true) 2484 2488 := fun _ hl hu => checked_in_range verified2484 hl hu
private theorem verified2488 : checkRange 2488 4 = true := rfl
private theorem half2488 : P199PureRanges.Between (fun i => check i = true) 2488 2492 := fun _ hl hu => checked_in_range verified2488 hl hu
private theorem verified2492 : checkRange 2492 4 = true := rfl
private theorem half2492 : P199PureRanges.Between (fun i => check i = true) 2492 2496 := fun _ hl hu => checked_in_range verified2492 hl hu
theorem block2448 : P199PureRanges.Between (fun i => check i = true) 2448 2496 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2448 (P199PureRanges.join half2452 half2456)) (P199PureRanges.join half2460 (P199PureRanges.join half2464 half2468))) (P199PureRanges.join (P199PureRanges.join half2472 (P199PureRanges.join half2476 half2480)) (P199PureRanges.join half2484 (P199PureRanges.join half2488 half2492))))
end P199.ArithmeticReturn.Pure
