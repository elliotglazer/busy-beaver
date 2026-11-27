module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3120 : checkRange 3120 2 = true := rfl
private theorem half3120 : P199PureRanges.Between (fun i => check i = true) 3120 3122 := fun _ hl hu => checked_in_range verified3120 hl hu
private theorem verified3122 : checkRange 3122 2 = true := rfl
private theorem half3122 : P199PureRanges.Between (fun i => check i = true) 3122 3124 := fun _ hl hu => checked_in_range verified3122 hl hu
private theorem verified3124 : checkRange 3124 2 = true := rfl
private theorem half3124 : P199PureRanges.Between (fun i => check i = true) 3124 3126 := fun _ hl hu => checked_in_range verified3124 hl hu
private theorem verified3126 : checkRange 3126 2 = true := rfl
private theorem half3126 : P199PureRanges.Between (fun i => check i = true) 3126 3128 := fun _ hl hu => checked_in_range verified3126 hl hu
private theorem verified3128 : checkRange 3128 2 = true := rfl
private theorem half3128 : P199PureRanges.Between (fun i => check i = true) 3128 3130 := fun _ hl hu => checked_in_range verified3128 hl hu
private theorem verified3130 : checkRange 3130 2 = true := rfl
private theorem half3130 : P199PureRanges.Between (fun i => check i = true) 3130 3132 := fun _ hl hu => checked_in_range verified3130 hl hu
private theorem verified3132 : checkRange 3132 2 = true := rfl
private theorem half3132 : P199PureRanges.Between (fun i => check i = true) 3132 3134 := fun _ hl hu => checked_in_range verified3132 hl hu
private theorem verified3134 : checkRange 3134 2 = true := rfl
private theorem half3134 : P199PureRanges.Between (fun i => check i = true) 3134 3136 := fun _ hl hu => checked_in_range verified3134 hl hu
private theorem verified3136 : checkRange 3136 2 = true := rfl
private theorem half3136 : P199PureRanges.Between (fun i => check i = true) 3136 3138 := fun _ hl hu => checked_in_range verified3136 hl hu
private theorem verified3138 : checkRange 3138 2 = true := rfl
private theorem half3138 : P199PureRanges.Between (fun i => check i = true) 3138 3140 := fun _ hl hu => checked_in_range verified3138 hl hu
private theorem verified3140 : checkRange 3140 2 = true := rfl
private theorem half3140 : P199PureRanges.Between (fun i => check i = true) 3140 3142 := fun _ hl hu => checked_in_range verified3140 hl hu
private theorem verified3142 : checkRange 3142 2 = true := rfl
private theorem half3142 : P199PureRanges.Between (fun i => check i = true) 3142 3144 := fun _ hl hu => checked_in_range verified3142 hl hu
private theorem verified3144 : checkRange 3144 2 = true := rfl
private theorem half3144 : P199PureRanges.Between (fun i => check i = true) 3144 3146 := fun _ hl hu => checked_in_range verified3144 hl hu
private theorem verified3146 : checkRange 3146 2 = true := rfl
private theorem half3146 : P199PureRanges.Between (fun i => check i = true) 3146 3148 := fun _ hl hu => checked_in_range verified3146 hl hu
private theorem verified3148 : checkRange 3148 2 = true := rfl
private theorem half3148 : P199PureRanges.Between (fun i => check i = true) 3148 3150 := fun _ hl hu => checked_in_range verified3148 hl hu
private theorem verified3150 : checkRange 3150 2 = true := rfl
private theorem half3150 : P199PureRanges.Between (fun i => check i = true) 3150 3152 := fun _ hl hu => checked_in_range verified3150 hl hu
private theorem verified3152 : checkRange 3152 2 = true := rfl
private theorem half3152 : P199PureRanges.Between (fun i => check i = true) 3152 3154 := fun _ hl hu => checked_in_range verified3152 hl hu
private theorem verified3154 : checkRange 3154 2 = true := rfl
private theorem half3154 : P199PureRanges.Between (fun i => check i = true) 3154 3156 := fun _ hl hu => checked_in_range verified3154 hl hu
private theorem verified3156 : checkRange 3156 2 = true := rfl
private theorem half3156 : P199PureRanges.Between (fun i => check i = true) 3156 3158 := fun _ hl hu => checked_in_range verified3156 hl hu
private theorem verified3158 : checkRange 3158 2 = true := rfl
private theorem half3158 : P199PureRanges.Between (fun i => check i = true) 3158 3160 := fun _ hl hu => checked_in_range verified3158 hl hu
private theorem verified3160 : checkRange 3160 2 = true := rfl
private theorem half3160 : P199PureRanges.Between (fun i => check i = true) 3160 3162 := fun _ hl hu => checked_in_range verified3160 hl hu
private theorem verified3162 : checkRange 3162 2 = true := rfl
private theorem half3162 : P199PureRanges.Between (fun i => check i = true) 3162 3164 := fun _ hl hu => checked_in_range verified3162 hl hu
private theorem verified3164 : checkRange 3164 2 = true := rfl
private theorem half3164 : P199PureRanges.Between (fun i => check i = true) 3164 3166 := fun _ hl hu => checked_in_range verified3164 hl hu
private theorem verified3166 : checkRange 3166 2 = true := rfl
private theorem half3166 : P199PureRanges.Between (fun i => check i = true) 3166 3168 := fun _ hl hu => checked_in_range verified3166 hl hu
theorem block3120 : P199PureRanges.Between (fun i => check i = true) 3120 3168 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3120 (P199PureRanges.join half3122 half3124)) (P199PureRanges.join half3126 (P199PureRanges.join half3128 half3130))) (P199PureRanges.join (P199PureRanges.join half3132 (P199PureRanges.join half3134 half3136)) (P199PureRanges.join half3138 (P199PureRanges.join half3140 half3142)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3144 (P199PureRanges.join half3146 half3148)) (P199PureRanges.join half3150 (P199PureRanges.join half3152 half3154))) (P199PureRanges.join (P199PureRanges.join half3156 (P199PureRanges.join half3158 half3160)) (P199PureRanges.join half3162 (P199PureRanges.join half3164 half3166)))))
end P199.FiniteCarry.Pure
