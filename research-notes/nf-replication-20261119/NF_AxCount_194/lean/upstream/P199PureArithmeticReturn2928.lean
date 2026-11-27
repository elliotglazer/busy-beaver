module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2928 : checkRange 2928 4 = true := rfl
private theorem half2928 : P199PureRanges.Between (fun i => check i = true) 2928 2932 := fun _ hl hu => checked_in_range verified2928 hl hu
private theorem verified2932 : checkRange 2932 4 = true := rfl
private theorem half2932 : P199PureRanges.Between (fun i => check i = true) 2932 2936 := fun _ hl hu => checked_in_range verified2932 hl hu
private theorem verified2936 : checkRange 2936 4 = true := rfl
private theorem half2936 : P199PureRanges.Between (fun i => check i = true) 2936 2940 := fun _ hl hu => checked_in_range verified2936 hl hu
private theorem verified2940 : checkRange 2940 4 = true := rfl
private theorem half2940 : P199PureRanges.Between (fun i => check i = true) 2940 2944 := fun _ hl hu => checked_in_range verified2940 hl hu
private theorem verified2944 : checkRange 2944 4 = true := rfl
private theorem half2944 : P199PureRanges.Between (fun i => check i = true) 2944 2948 := fun _ hl hu => checked_in_range verified2944 hl hu
private theorem verified2948 : checkRange 2948 4 = true := rfl
private theorem half2948 : P199PureRanges.Between (fun i => check i = true) 2948 2952 := fun _ hl hu => checked_in_range verified2948 hl hu
private theorem verified2952 : checkRange 2952 4 = true := rfl
private theorem half2952 : P199PureRanges.Between (fun i => check i = true) 2952 2956 := fun _ hl hu => checked_in_range verified2952 hl hu
private theorem verified2956 : checkRange 2956 4 = true := rfl
private theorem half2956 : P199PureRanges.Between (fun i => check i = true) 2956 2960 := fun _ hl hu => checked_in_range verified2956 hl hu
private theorem verified2960 : checkRange 2960 4 = true := rfl
private theorem half2960 : P199PureRanges.Between (fun i => check i = true) 2960 2964 := fun _ hl hu => checked_in_range verified2960 hl hu
private theorem verified2964 : checkRange 2964 4 = true := rfl
private theorem half2964 : P199PureRanges.Between (fun i => check i = true) 2964 2968 := fun _ hl hu => checked_in_range verified2964 hl hu
private theorem verified2968 : checkRange 2968 4 = true := rfl
private theorem half2968 : P199PureRanges.Between (fun i => check i = true) 2968 2972 := fun _ hl hu => checked_in_range verified2968 hl hu
private theorem verified2972 : checkRange 2972 4 = true := rfl
private theorem half2972 : P199PureRanges.Between (fun i => check i = true) 2972 2976 := fun _ hl hu => checked_in_range verified2972 hl hu
theorem block2928 : P199PureRanges.Between (fun i => check i = true) 2928 2976 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2928 (P199PureRanges.join half2932 half2936)) (P199PureRanges.join half2940 (P199PureRanges.join half2944 half2948))) (P199PureRanges.join (P199PureRanges.join half2952 (P199PureRanges.join half2956 half2960)) (P199PureRanges.join half2964 (P199PureRanges.join half2968 half2972))))
end P199.ArithmeticReturn.Pure
