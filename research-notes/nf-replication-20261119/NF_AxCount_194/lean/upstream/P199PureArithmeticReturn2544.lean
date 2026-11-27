module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2544 : checkRange 2544 4 = true := rfl
private theorem half2544 : P199PureRanges.Between (fun i => check i = true) 2544 2548 := fun _ hl hu => checked_in_range verified2544 hl hu
private theorem verified2548 : checkRange 2548 4 = true := rfl
private theorem half2548 : P199PureRanges.Between (fun i => check i = true) 2548 2552 := fun _ hl hu => checked_in_range verified2548 hl hu
private theorem verified2552 : checkRange 2552 4 = true := rfl
private theorem half2552 : P199PureRanges.Between (fun i => check i = true) 2552 2556 := fun _ hl hu => checked_in_range verified2552 hl hu
private theorem verified2556 : checkRange 2556 4 = true := rfl
private theorem half2556 : P199PureRanges.Between (fun i => check i = true) 2556 2560 := fun _ hl hu => checked_in_range verified2556 hl hu
private theorem verified2560 : checkRange 2560 4 = true := rfl
private theorem half2560 : P199PureRanges.Between (fun i => check i = true) 2560 2564 := fun _ hl hu => checked_in_range verified2560 hl hu
private theorem verified2564 : checkRange 2564 4 = true := rfl
private theorem half2564 : P199PureRanges.Between (fun i => check i = true) 2564 2568 := fun _ hl hu => checked_in_range verified2564 hl hu
private theorem verified2568 : checkRange 2568 4 = true := rfl
private theorem half2568 : P199PureRanges.Between (fun i => check i = true) 2568 2572 := fun _ hl hu => checked_in_range verified2568 hl hu
private theorem verified2572 : checkRange 2572 4 = true := rfl
private theorem half2572 : P199PureRanges.Between (fun i => check i = true) 2572 2576 := fun _ hl hu => checked_in_range verified2572 hl hu
private theorem verified2576 : checkRange 2576 4 = true := rfl
private theorem half2576 : P199PureRanges.Between (fun i => check i = true) 2576 2580 := fun _ hl hu => checked_in_range verified2576 hl hu
private theorem verified2580 : checkRange 2580 4 = true := rfl
private theorem half2580 : P199PureRanges.Between (fun i => check i = true) 2580 2584 := fun _ hl hu => checked_in_range verified2580 hl hu
private theorem verified2584 : checkRange 2584 4 = true := rfl
private theorem half2584 : P199PureRanges.Between (fun i => check i = true) 2584 2588 := fun _ hl hu => checked_in_range verified2584 hl hu
private theorem verified2588 : checkRange 2588 4 = true := rfl
private theorem half2588 : P199PureRanges.Between (fun i => check i = true) 2588 2592 := fun _ hl hu => checked_in_range verified2588 hl hu
theorem block2544 : P199PureRanges.Between (fun i => check i = true) 2544 2592 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2544 (P199PureRanges.join half2548 half2552)) (P199PureRanges.join half2556 (P199PureRanges.join half2560 half2564))) (P199PureRanges.join (P199PureRanges.join half2568 (P199PureRanges.join half2572 half2576)) (P199PureRanges.join half2580 (P199PureRanges.join half2584 half2588))))
end P199.ArithmeticReturn.Pure
