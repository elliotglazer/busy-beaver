module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2640 : checkRange 2640 2 = true := rfl
private theorem half2640 : P199PureRanges.Between (fun i => check i = true) 2640 2642 := fun _ hl hu => checked_in_range verified2640 hl hu
private theorem verified2642 : checkRange 2642 2 = true := rfl
private theorem half2642 : P199PureRanges.Between (fun i => check i = true) 2642 2644 := fun _ hl hu => checked_in_range verified2642 hl hu
private theorem verified2644 : checkRange 2644 2 = true := rfl
private theorem half2644 : P199PureRanges.Between (fun i => check i = true) 2644 2646 := fun _ hl hu => checked_in_range verified2644 hl hu
private theorem verified2646 : checkRange 2646 2 = true := rfl
private theorem half2646 : P199PureRanges.Between (fun i => check i = true) 2646 2648 := fun _ hl hu => checked_in_range verified2646 hl hu
private theorem verified2648 : checkRange 2648 2 = true := rfl
private theorem half2648 : P199PureRanges.Between (fun i => check i = true) 2648 2650 := fun _ hl hu => checked_in_range verified2648 hl hu
private theorem verified2650 : checkRange 2650 2 = true := rfl
private theorem half2650 : P199PureRanges.Between (fun i => check i = true) 2650 2652 := fun _ hl hu => checked_in_range verified2650 hl hu
private theorem verified2652 : checkRange 2652 2 = true := rfl
private theorem half2652 : P199PureRanges.Between (fun i => check i = true) 2652 2654 := fun _ hl hu => checked_in_range verified2652 hl hu
private theorem verified2654 : checkRange 2654 2 = true := rfl
private theorem half2654 : P199PureRanges.Between (fun i => check i = true) 2654 2656 := fun _ hl hu => checked_in_range verified2654 hl hu
private theorem verified2656 : checkRange 2656 2 = true := rfl
private theorem half2656 : P199PureRanges.Between (fun i => check i = true) 2656 2658 := fun _ hl hu => checked_in_range verified2656 hl hu
private theorem verified2658 : checkRange 2658 2 = true := rfl
private theorem half2658 : P199PureRanges.Between (fun i => check i = true) 2658 2660 := fun _ hl hu => checked_in_range verified2658 hl hu
private theorem verified2660 : checkRange 2660 2 = true := rfl
private theorem half2660 : P199PureRanges.Between (fun i => check i = true) 2660 2662 := fun _ hl hu => checked_in_range verified2660 hl hu
private theorem verified2662 : checkRange 2662 2 = true := rfl
private theorem half2662 : P199PureRanges.Between (fun i => check i = true) 2662 2664 := fun _ hl hu => checked_in_range verified2662 hl hu
private theorem verified2664 : checkRange 2664 2 = true := rfl
private theorem half2664 : P199PureRanges.Between (fun i => check i = true) 2664 2666 := fun _ hl hu => checked_in_range verified2664 hl hu
private theorem verified2666 : checkRange 2666 2 = true := rfl
private theorem half2666 : P199PureRanges.Between (fun i => check i = true) 2666 2668 := fun _ hl hu => checked_in_range verified2666 hl hu
private theorem verified2668 : checkRange 2668 2 = true := rfl
private theorem half2668 : P199PureRanges.Between (fun i => check i = true) 2668 2670 := fun _ hl hu => checked_in_range verified2668 hl hu
private theorem verified2670 : checkRange 2670 2 = true := rfl
private theorem half2670 : P199PureRanges.Between (fun i => check i = true) 2670 2672 := fun _ hl hu => checked_in_range verified2670 hl hu
private theorem verified2672 : checkRange 2672 2 = true := rfl
private theorem half2672 : P199PureRanges.Between (fun i => check i = true) 2672 2674 := fun _ hl hu => checked_in_range verified2672 hl hu
private theorem verified2674 : checkRange 2674 2 = true := rfl
private theorem half2674 : P199PureRanges.Between (fun i => check i = true) 2674 2676 := fun _ hl hu => checked_in_range verified2674 hl hu
private theorem verified2676 : checkRange 2676 2 = true := rfl
private theorem half2676 : P199PureRanges.Between (fun i => check i = true) 2676 2678 := fun _ hl hu => checked_in_range verified2676 hl hu
private theorem verified2678 : checkRange 2678 2 = true := rfl
private theorem half2678 : P199PureRanges.Between (fun i => check i = true) 2678 2680 := fun _ hl hu => checked_in_range verified2678 hl hu
private theorem verified2680 : checkRange 2680 2 = true := rfl
private theorem half2680 : P199PureRanges.Between (fun i => check i = true) 2680 2682 := fun _ hl hu => checked_in_range verified2680 hl hu
private theorem verified2682 : checkRange 2682 2 = true := rfl
private theorem half2682 : P199PureRanges.Between (fun i => check i = true) 2682 2684 := fun _ hl hu => checked_in_range verified2682 hl hu
private theorem verified2684 : checkRange 2684 2 = true := rfl
private theorem half2684 : P199PureRanges.Between (fun i => check i = true) 2684 2686 := fun _ hl hu => checked_in_range verified2684 hl hu
private theorem verified2686 : checkRange 2686 2 = true := rfl
private theorem half2686 : P199PureRanges.Between (fun i => check i = true) 2686 2688 := fun _ hl hu => checked_in_range verified2686 hl hu
theorem block2640 : P199PureRanges.Between (fun i => check i = true) 2640 2688 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2640 (P199PureRanges.join half2642 half2644)) (P199PureRanges.join half2646 (P199PureRanges.join half2648 half2650))) (P199PureRanges.join (P199PureRanges.join half2652 (P199PureRanges.join half2654 half2656)) (P199PureRanges.join half2658 (P199PureRanges.join half2660 half2662)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2664 (P199PureRanges.join half2666 half2668)) (P199PureRanges.join half2670 (P199PureRanges.join half2672 half2674))) (P199PureRanges.join (P199PureRanges.join half2676 (P199PureRanges.join half2678 half2680)) (P199PureRanges.join half2682 (P199PureRanges.join half2684 half2686)))))
end P199.FiniteCarry.Pure
