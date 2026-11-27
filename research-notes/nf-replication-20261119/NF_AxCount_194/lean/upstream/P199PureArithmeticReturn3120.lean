module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified3120 : checkRange 3120 4 = true := rfl
private theorem half3120 : P199PureRanges.Between (fun i => check i = true) 3120 3124 := fun _ hl hu => checked_in_range verified3120 hl hu
private theorem verified3124 : checkRange 3124 4 = true := rfl
private theorem half3124 : P199PureRanges.Between (fun i => check i = true) 3124 3128 := fun _ hl hu => checked_in_range verified3124 hl hu
private theorem verified3128 : checkRange 3128 4 = true := rfl
private theorem half3128 : P199PureRanges.Between (fun i => check i = true) 3128 3132 := fun _ hl hu => checked_in_range verified3128 hl hu
private theorem verified3132 : checkRange 3132 4 = true := rfl
private theorem half3132 : P199PureRanges.Between (fun i => check i = true) 3132 3136 := fun _ hl hu => checked_in_range verified3132 hl hu
private theorem verified3136 : checkRange 3136 4 = true := rfl
private theorem half3136 : P199PureRanges.Between (fun i => check i = true) 3136 3140 := fun _ hl hu => checked_in_range verified3136 hl hu
private theorem verified3140 : checkRange 3140 4 = true := rfl
private theorem half3140 : P199PureRanges.Between (fun i => check i = true) 3140 3144 := fun _ hl hu => checked_in_range verified3140 hl hu
private theorem verified3144 : checkRange 3144 4 = true := rfl
private theorem half3144 : P199PureRanges.Between (fun i => check i = true) 3144 3148 := fun _ hl hu => checked_in_range verified3144 hl hu
private theorem verified3148 : checkRange 3148 4 = true := rfl
private theorem half3148 : P199PureRanges.Between (fun i => check i = true) 3148 3152 := fun _ hl hu => checked_in_range verified3148 hl hu
private theorem verified3152 : checkRange 3152 4 = true := rfl
private theorem half3152 : P199PureRanges.Between (fun i => check i = true) 3152 3156 := fun _ hl hu => checked_in_range verified3152 hl hu
private theorem verified3156 : checkRange 3156 4 = true := rfl
private theorem half3156 : P199PureRanges.Between (fun i => check i = true) 3156 3160 := fun _ hl hu => checked_in_range verified3156 hl hu
private theorem verified3160 : checkRange 3160 4 = true := rfl
private theorem half3160 : P199PureRanges.Between (fun i => check i = true) 3160 3164 := fun _ hl hu => checked_in_range verified3160 hl hu
private theorem verified3164 : checkRange 3164 4 = true := rfl
private theorem half3164 : P199PureRanges.Between (fun i => check i = true) 3164 3168 := fun _ hl hu => checked_in_range verified3164 hl hu
theorem block3120 : P199PureRanges.Between (fun i => check i = true) 3120 3168 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3120 (P199PureRanges.join half3124 half3128)) (P199PureRanges.join half3132 (P199PureRanges.join half3136 half3140))) (P199PureRanges.join (P199PureRanges.join half3144 (P199PureRanges.join half3148 half3152)) (P199PureRanges.join half3156 (P199PureRanges.join half3160 half3164))))
end P199.ArithmeticReturn.Pure
