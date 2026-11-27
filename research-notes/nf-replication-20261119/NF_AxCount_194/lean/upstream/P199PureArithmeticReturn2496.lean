module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2496 : checkRange 2496 4 = true := rfl
private theorem half2496 : P199PureRanges.Between (fun i => check i = true) 2496 2500 := fun _ hl hu => checked_in_range verified2496 hl hu
private theorem verified2500 : checkRange 2500 4 = true := rfl
private theorem half2500 : P199PureRanges.Between (fun i => check i = true) 2500 2504 := fun _ hl hu => checked_in_range verified2500 hl hu
private theorem verified2504 : checkRange 2504 4 = true := rfl
private theorem half2504 : P199PureRanges.Between (fun i => check i = true) 2504 2508 := fun _ hl hu => checked_in_range verified2504 hl hu
private theorem verified2508 : checkRange 2508 4 = true := rfl
private theorem half2508 : P199PureRanges.Between (fun i => check i = true) 2508 2512 := fun _ hl hu => checked_in_range verified2508 hl hu
private theorem verified2512 : checkRange 2512 4 = true := rfl
private theorem half2512 : P199PureRanges.Between (fun i => check i = true) 2512 2516 := fun _ hl hu => checked_in_range verified2512 hl hu
private theorem verified2516 : checkRange 2516 4 = true := rfl
private theorem half2516 : P199PureRanges.Between (fun i => check i = true) 2516 2520 := fun _ hl hu => checked_in_range verified2516 hl hu
private theorem verified2520 : checkRange 2520 4 = true := rfl
private theorem half2520 : P199PureRanges.Between (fun i => check i = true) 2520 2524 := fun _ hl hu => checked_in_range verified2520 hl hu
private theorem verified2524 : checkRange 2524 4 = true := rfl
private theorem half2524 : P199PureRanges.Between (fun i => check i = true) 2524 2528 := fun _ hl hu => checked_in_range verified2524 hl hu
private theorem verified2528 : checkRange 2528 4 = true := rfl
private theorem half2528 : P199PureRanges.Between (fun i => check i = true) 2528 2532 := fun _ hl hu => checked_in_range verified2528 hl hu
private theorem verified2532 : checkRange 2532 4 = true := rfl
private theorem half2532 : P199PureRanges.Between (fun i => check i = true) 2532 2536 := fun _ hl hu => checked_in_range verified2532 hl hu
private theorem verified2536 : checkRange 2536 4 = true := rfl
private theorem half2536 : P199PureRanges.Between (fun i => check i = true) 2536 2540 := fun _ hl hu => checked_in_range verified2536 hl hu
private theorem verified2540 : checkRange 2540 4 = true := rfl
private theorem half2540 : P199PureRanges.Between (fun i => check i = true) 2540 2544 := fun _ hl hu => checked_in_range verified2540 hl hu
theorem block2496 : P199PureRanges.Between (fun i => check i = true) 2496 2544 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2496 (P199PureRanges.join half2500 half2504)) (P199PureRanges.join half2508 (P199PureRanges.join half2512 half2516))) (P199PureRanges.join (P199PureRanges.join half2520 (P199PureRanges.join half2524 half2528)) (P199PureRanges.join half2532 (P199PureRanges.join half2536 half2540))))
end P199.ArithmeticReturn.Pure
