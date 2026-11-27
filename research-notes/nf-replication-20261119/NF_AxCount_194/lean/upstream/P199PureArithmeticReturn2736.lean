module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2736 : checkRange 2736 4 = true := rfl
private theorem half2736 : P199PureRanges.Between (fun i => check i = true) 2736 2740 := fun _ hl hu => checked_in_range verified2736 hl hu
private theorem verified2740 : checkRange 2740 4 = true := rfl
private theorem half2740 : P199PureRanges.Between (fun i => check i = true) 2740 2744 := fun _ hl hu => checked_in_range verified2740 hl hu
private theorem verified2744 : checkRange 2744 4 = true := rfl
private theorem half2744 : P199PureRanges.Between (fun i => check i = true) 2744 2748 := fun _ hl hu => checked_in_range verified2744 hl hu
private theorem verified2748 : checkRange 2748 4 = true := rfl
private theorem half2748 : P199PureRanges.Between (fun i => check i = true) 2748 2752 := fun _ hl hu => checked_in_range verified2748 hl hu
private theorem verified2752 : checkRange 2752 4 = true := rfl
private theorem half2752 : P199PureRanges.Between (fun i => check i = true) 2752 2756 := fun _ hl hu => checked_in_range verified2752 hl hu
private theorem verified2756 : checkRange 2756 4 = true := rfl
private theorem half2756 : P199PureRanges.Between (fun i => check i = true) 2756 2760 := fun _ hl hu => checked_in_range verified2756 hl hu
private theorem verified2760 : checkRange 2760 4 = true := rfl
private theorem half2760 : P199PureRanges.Between (fun i => check i = true) 2760 2764 := fun _ hl hu => checked_in_range verified2760 hl hu
private theorem verified2764 : checkRange 2764 4 = true := rfl
private theorem half2764 : P199PureRanges.Between (fun i => check i = true) 2764 2768 := fun _ hl hu => checked_in_range verified2764 hl hu
private theorem verified2768 : checkRange 2768 4 = true := rfl
private theorem half2768 : P199PureRanges.Between (fun i => check i = true) 2768 2772 := fun _ hl hu => checked_in_range verified2768 hl hu
private theorem verified2772 : checkRange 2772 4 = true := rfl
private theorem half2772 : P199PureRanges.Between (fun i => check i = true) 2772 2776 := fun _ hl hu => checked_in_range verified2772 hl hu
private theorem verified2776 : checkRange 2776 4 = true := rfl
private theorem half2776 : P199PureRanges.Between (fun i => check i = true) 2776 2780 := fun _ hl hu => checked_in_range verified2776 hl hu
private theorem verified2780 : checkRange 2780 4 = true := rfl
private theorem half2780 : P199PureRanges.Between (fun i => check i = true) 2780 2784 := fun _ hl hu => checked_in_range verified2780 hl hu
theorem block2736 : P199PureRanges.Between (fun i => check i = true) 2736 2784 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2736 (P199PureRanges.join half2740 half2744)) (P199PureRanges.join half2748 (P199PureRanges.join half2752 half2756))) (P199PureRanges.join (P199PureRanges.join half2760 (P199PureRanges.join half2764 half2768)) (P199PureRanges.join half2772 (P199PureRanges.join half2776 half2780))))
end P199.ArithmeticReturn.Pure
