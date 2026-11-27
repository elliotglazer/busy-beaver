module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2880 : checkRange 2880 4 = true := rfl
private theorem half2880 : P199PureRanges.Between (fun i => check i = true) 2880 2884 := fun _ hl hu => checked_in_range verified2880 hl hu
private theorem verified2884 : checkRange 2884 4 = true := rfl
private theorem half2884 : P199PureRanges.Between (fun i => check i = true) 2884 2888 := fun _ hl hu => checked_in_range verified2884 hl hu
private theorem verified2888 : checkRange 2888 4 = true := rfl
private theorem half2888 : P199PureRanges.Between (fun i => check i = true) 2888 2892 := fun _ hl hu => checked_in_range verified2888 hl hu
private theorem verified2892 : checkRange 2892 4 = true := rfl
private theorem half2892 : P199PureRanges.Between (fun i => check i = true) 2892 2896 := fun _ hl hu => checked_in_range verified2892 hl hu
private theorem verified2896 : checkRange 2896 4 = true := rfl
private theorem half2896 : P199PureRanges.Between (fun i => check i = true) 2896 2900 := fun _ hl hu => checked_in_range verified2896 hl hu
private theorem verified2900 : checkRange 2900 4 = true := rfl
private theorem half2900 : P199PureRanges.Between (fun i => check i = true) 2900 2904 := fun _ hl hu => checked_in_range verified2900 hl hu
private theorem verified2904 : checkRange 2904 4 = true := rfl
private theorem half2904 : P199PureRanges.Between (fun i => check i = true) 2904 2908 := fun _ hl hu => checked_in_range verified2904 hl hu
private theorem verified2908 : checkRange 2908 4 = true := rfl
private theorem half2908 : P199PureRanges.Between (fun i => check i = true) 2908 2912 := fun _ hl hu => checked_in_range verified2908 hl hu
private theorem verified2912 : checkRange 2912 4 = true := rfl
private theorem half2912 : P199PureRanges.Between (fun i => check i = true) 2912 2916 := fun _ hl hu => checked_in_range verified2912 hl hu
private theorem verified2916 : checkRange 2916 4 = true := rfl
private theorem half2916 : P199PureRanges.Between (fun i => check i = true) 2916 2920 := fun _ hl hu => checked_in_range verified2916 hl hu
private theorem verified2920 : checkRange 2920 4 = true := rfl
private theorem half2920 : P199PureRanges.Between (fun i => check i = true) 2920 2924 := fun _ hl hu => checked_in_range verified2920 hl hu
private theorem verified2924 : checkRange 2924 4 = true := rfl
private theorem half2924 : P199PureRanges.Between (fun i => check i = true) 2924 2928 := fun _ hl hu => checked_in_range verified2924 hl hu
theorem block2880 : P199PureRanges.Between (fun i => check i = true) 2880 2928 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2880 (P199PureRanges.join half2884 half2888)) (P199PureRanges.join half2892 (P199PureRanges.join half2896 half2900))) (P199PureRanges.join (P199PureRanges.join half2904 (P199PureRanges.join half2908 half2912)) (P199PureRanges.join half2916 (P199PureRanges.join half2920 half2924))))
end P199.ArithmeticReturn.Pure
