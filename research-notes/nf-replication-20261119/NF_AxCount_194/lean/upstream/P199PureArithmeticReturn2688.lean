module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2688 : checkRange 2688 4 = true := rfl
private theorem half2688 : P199PureRanges.Between (fun i => check i = true) 2688 2692 := fun _ hl hu => checked_in_range verified2688 hl hu
private theorem verified2692 : checkRange 2692 4 = true := rfl
private theorem half2692 : P199PureRanges.Between (fun i => check i = true) 2692 2696 := fun _ hl hu => checked_in_range verified2692 hl hu
private theorem verified2696 : checkRange 2696 4 = true := rfl
private theorem half2696 : P199PureRanges.Between (fun i => check i = true) 2696 2700 := fun _ hl hu => checked_in_range verified2696 hl hu
private theorem verified2700 : checkRange 2700 4 = true := rfl
private theorem half2700 : P199PureRanges.Between (fun i => check i = true) 2700 2704 := fun _ hl hu => checked_in_range verified2700 hl hu
private theorem verified2704 : checkRange 2704 4 = true := rfl
private theorem half2704 : P199PureRanges.Between (fun i => check i = true) 2704 2708 := fun _ hl hu => checked_in_range verified2704 hl hu
private theorem verified2708 : checkRange 2708 4 = true := rfl
private theorem half2708 : P199PureRanges.Between (fun i => check i = true) 2708 2712 := fun _ hl hu => checked_in_range verified2708 hl hu
private theorem verified2712 : checkRange 2712 4 = true := rfl
private theorem half2712 : P199PureRanges.Between (fun i => check i = true) 2712 2716 := fun _ hl hu => checked_in_range verified2712 hl hu
private theorem verified2716 : checkRange 2716 4 = true := rfl
private theorem half2716 : P199PureRanges.Between (fun i => check i = true) 2716 2720 := fun _ hl hu => checked_in_range verified2716 hl hu
private theorem verified2720 : checkRange 2720 4 = true := rfl
private theorem half2720 : P199PureRanges.Between (fun i => check i = true) 2720 2724 := fun _ hl hu => checked_in_range verified2720 hl hu
private theorem verified2724 : checkRange 2724 4 = true := rfl
private theorem half2724 : P199PureRanges.Between (fun i => check i = true) 2724 2728 := fun _ hl hu => checked_in_range verified2724 hl hu
private theorem verified2728 : checkRange 2728 4 = true := rfl
private theorem half2728 : P199PureRanges.Between (fun i => check i = true) 2728 2732 := fun _ hl hu => checked_in_range verified2728 hl hu
private theorem verified2732 : checkRange 2732 4 = true := rfl
private theorem half2732 : P199PureRanges.Between (fun i => check i = true) 2732 2736 := fun _ hl hu => checked_in_range verified2732 hl hu
theorem block2688 : P199PureRanges.Between (fun i => check i = true) 2688 2736 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2688 (P199PureRanges.join half2692 half2696)) (P199PureRanges.join half2700 (P199PureRanges.join half2704 half2708))) (P199PureRanges.join (P199PureRanges.join half2712 (P199PureRanges.join half2716 half2720)) (P199PureRanges.join half2724 (P199PureRanges.join half2728 half2732))))
end P199.ArithmeticReturn.Pure
