module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2592 : checkRange 2592 4 = true := rfl
private theorem half2592 : P199PureRanges.Between (fun i => check i = true) 2592 2596 := fun _ hl hu => checked_in_range verified2592 hl hu
private theorem verified2596 : checkRange 2596 4 = true := rfl
private theorem half2596 : P199PureRanges.Between (fun i => check i = true) 2596 2600 := fun _ hl hu => checked_in_range verified2596 hl hu
private theorem verified2600 : checkRange 2600 4 = true := rfl
private theorem half2600 : P199PureRanges.Between (fun i => check i = true) 2600 2604 := fun _ hl hu => checked_in_range verified2600 hl hu
private theorem verified2604 : checkRange 2604 4 = true := rfl
private theorem half2604 : P199PureRanges.Between (fun i => check i = true) 2604 2608 := fun _ hl hu => checked_in_range verified2604 hl hu
private theorem verified2608 : checkRange 2608 4 = true := rfl
private theorem half2608 : P199PureRanges.Between (fun i => check i = true) 2608 2612 := fun _ hl hu => checked_in_range verified2608 hl hu
private theorem verified2612 : checkRange 2612 4 = true := rfl
private theorem half2612 : P199PureRanges.Between (fun i => check i = true) 2612 2616 := fun _ hl hu => checked_in_range verified2612 hl hu
private theorem verified2616 : checkRange 2616 4 = true := rfl
private theorem half2616 : P199PureRanges.Between (fun i => check i = true) 2616 2620 := fun _ hl hu => checked_in_range verified2616 hl hu
private theorem verified2620 : checkRange 2620 4 = true := rfl
private theorem half2620 : P199PureRanges.Between (fun i => check i = true) 2620 2624 := fun _ hl hu => checked_in_range verified2620 hl hu
private theorem verified2624 : checkRange 2624 4 = true := rfl
private theorem half2624 : P199PureRanges.Between (fun i => check i = true) 2624 2628 := fun _ hl hu => checked_in_range verified2624 hl hu
private theorem verified2628 : checkRange 2628 4 = true := rfl
private theorem half2628 : P199PureRanges.Between (fun i => check i = true) 2628 2632 := fun _ hl hu => checked_in_range verified2628 hl hu
private theorem verified2632 : checkRange 2632 4 = true := rfl
private theorem half2632 : P199PureRanges.Between (fun i => check i = true) 2632 2636 := fun _ hl hu => checked_in_range verified2632 hl hu
private theorem verified2636 : checkRange 2636 4 = true := rfl
private theorem half2636 : P199PureRanges.Between (fun i => check i = true) 2636 2640 := fun _ hl hu => checked_in_range verified2636 hl hu
theorem block2592 : P199PureRanges.Between (fun i => check i = true) 2592 2640 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2592 (P199PureRanges.join half2596 half2600)) (P199PureRanges.join half2604 (P199PureRanges.join half2608 half2612))) (P199PureRanges.join (P199PureRanges.join half2616 (P199PureRanges.join half2620 half2624)) (P199PureRanges.join half2628 (P199PureRanges.join half2632 half2636))))
end P199.ArithmeticReturn.Pure
