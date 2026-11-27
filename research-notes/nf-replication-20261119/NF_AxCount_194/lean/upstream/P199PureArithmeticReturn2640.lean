module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2640 : checkRange 2640 4 = true := rfl
private theorem half2640 : P199PureRanges.Between (fun i => check i = true) 2640 2644 := fun _ hl hu => checked_in_range verified2640 hl hu
private theorem verified2644 : checkRange 2644 4 = true := rfl
private theorem half2644 : P199PureRanges.Between (fun i => check i = true) 2644 2648 := fun _ hl hu => checked_in_range verified2644 hl hu
private theorem verified2648 : checkRange 2648 4 = true := rfl
private theorem half2648 : P199PureRanges.Between (fun i => check i = true) 2648 2652 := fun _ hl hu => checked_in_range verified2648 hl hu
private theorem verified2652 : checkRange 2652 4 = true := rfl
private theorem half2652 : P199PureRanges.Between (fun i => check i = true) 2652 2656 := fun _ hl hu => checked_in_range verified2652 hl hu
private theorem verified2656 : checkRange 2656 4 = true := rfl
private theorem half2656 : P199PureRanges.Between (fun i => check i = true) 2656 2660 := fun _ hl hu => checked_in_range verified2656 hl hu
private theorem verified2660 : checkRange 2660 4 = true := rfl
private theorem half2660 : P199PureRanges.Between (fun i => check i = true) 2660 2664 := fun _ hl hu => checked_in_range verified2660 hl hu
private theorem verified2664 : checkRange 2664 4 = true := rfl
private theorem half2664 : P199PureRanges.Between (fun i => check i = true) 2664 2668 := fun _ hl hu => checked_in_range verified2664 hl hu
private theorem verified2668 : checkRange 2668 4 = true := rfl
private theorem half2668 : P199PureRanges.Between (fun i => check i = true) 2668 2672 := fun _ hl hu => checked_in_range verified2668 hl hu
private theorem verified2672 : checkRange 2672 4 = true := rfl
private theorem half2672 : P199PureRanges.Between (fun i => check i = true) 2672 2676 := fun _ hl hu => checked_in_range verified2672 hl hu
private theorem verified2676 : checkRange 2676 4 = true := rfl
private theorem half2676 : P199PureRanges.Between (fun i => check i = true) 2676 2680 := fun _ hl hu => checked_in_range verified2676 hl hu
private theorem verified2680 : checkRange 2680 4 = true := rfl
private theorem half2680 : P199PureRanges.Between (fun i => check i = true) 2680 2684 := fun _ hl hu => checked_in_range verified2680 hl hu
private theorem verified2684 : checkRange 2684 4 = true := rfl
private theorem half2684 : P199PureRanges.Between (fun i => check i = true) 2684 2688 := fun _ hl hu => checked_in_range verified2684 hl hu
theorem block2640 : P199PureRanges.Between (fun i => check i = true) 2640 2688 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2640 (P199PureRanges.join half2644 half2648)) (P199PureRanges.join half2652 (P199PureRanges.join half2656 half2660))) (P199PureRanges.join (P199PureRanges.join half2664 (P199PureRanges.join half2668 half2672)) (P199PureRanges.join half2676 (P199PureRanges.join half2680 half2684))))
end P199.ArithmeticReturn.Pure
