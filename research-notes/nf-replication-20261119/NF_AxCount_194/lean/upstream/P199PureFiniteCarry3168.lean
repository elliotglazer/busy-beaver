module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3168 : checkRange 3168 2 = true := rfl
private theorem half3168 : P199PureRanges.Between (fun i => check i = true) 3168 3170 := fun _ hl hu => checked_in_range verified3168 hl hu
private theorem verified3170 : checkRange 3170 2 = true := rfl
private theorem half3170 : P199PureRanges.Between (fun i => check i = true) 3170 3172 := fun _ hl hu => checked_in_range verified3170 hl hu
private theorem verified3172 : checkRange 3172 2 = true := rfl
private theorem half3172 : P199PureRanges.Between (fun i => check i = true) 3172 3174 := fun _ hl hu => checked_in_range verified3172 hl hu
private theorem verified3174 : checkRange 3174 2 = true := rfl
private theorem half3174 : P199PureRanges.Between (fun i => check i = true) 3174 3176 := fun _ hl hu => checked_in_range verified3174 hl hu
private theorem verified3176 : checkRange 3176 2 = true := rfl
private theorem half3176 : P199PureRanges.Between (fun i => check i = true) 3176 3178 := fun _ hl hu => checked_in_range verified3176 hl hu
private theorem verified3178 : checkRange 3178 2 = true := rfl
private theorem half3178 : P199PureRanges.Between (fun i => check i = true) 3178 3180 := fun _ hl hu => checked_in_range verified3178 hl hu
private theorem verified3180 : checkRange 3180 2 = true := rfl
private theorem half3180 : P199PureRanges.Between (fun i => check i = true) 3180 3182 := fun _ hl hu => checked_in_range verified3180 hl hu
private theorem verified3182 : checkRange 3182 2 = true := rfl
private theorem half3182 : P199PureRanges.Between (fun i => check i = true) 3182 3184 := fun _ hl hu => checked_in_range verified3182 hl hu
private theorem verified3184 : checkRange 3184 2 = true := rfl
private theorem half3184 : P199PureRanges.Between (fun i => check i = true) 3184 3186 := fun _ hl hu => checked_in_range verified3184 hl hu
private theorem verified3186 : checkRange 3186 2 = true := rfl
private theorem half3186 : P199PureRanges.Between (fun i => check i = true) 3186 3188 := fun _ hl hu => checked_in_range verified3186 hl hu
private theorem verified3188 : checkRange 3188 2 = true := rfl
private theorem half3188 : P199PureRanges.Between (fun i => check i = true) 3188 3190 := fun _ hl hu => checked_in_range verified3188 hl hu
private theorem verified3190 : checkRange 3190 2 = true := rfl
private theorem half3190 : P199PureRanges.Between (fun i => check i = true) 3190 3192 := fun _ hl hu => checked_in_range verified3190 hl hu
private theorem verified3192 : checkRange 3192 2 = true := rfl
private theorem half3192 : P199PureRanges.Between (fun i => check i = true) 3192 3194 := fun _ hl hu => checked_in_range verified3192 hl hu
private theorem verified3194 : checkRange 3194 2 = true := rfl
private theorem half3194 : P199PureRanges.Between (fun i => check i = true) 3194 3196 := fun _ hl hu => checked_in_range verified3194 hl hu
private theorem verified3196 : checkRange 3196 2 = true := rfl
private theorem half3196 : P199PureRanges.Between (fun i => check i = true) 3196 3198 := fun _ hl hu => checked_in_range verified3196 hl hu
private theorem verified3198 : checkRange 3198 2 = true := rfl
private theorem half3198 : P199PureRanges.Between (fun i => check i = true) 3198 3200 := fun _ hl hu => checked_in_range verified3198 hl hu
private theorem verified3200 : checkRange 3200 2 = true := rfl
private theorem half3200 : P199PureRanges.Between (fun i => check i = true) 3200 3202 := fun _ hl hu => checked_in_range verified3200 hl hu
private theorem verified3202 : checkRange 3202 2 = true := rfl
private theorem half3202 : P199PureRanges.Between (fun i => check i = true) 3202 3204 := fun _ hl hu => checked_in_range verified3202 hl hu
private theorem verified3204 : checkRange 3204 2 = true := rfl
private theorem half3204 : P199PureRanges.Between (fun i => check i = true) 3204 3206 := fun _ hl hu => checked_in_range verified3204 hl hu
private theorem verified3206 : checkRange 3206 2 = true := rfl
private theorem half3206 : P199PureRanges.Between (fun i => check i = true) 3206 3208 := fun _ hl hu => checked_in_range verified3206 hl hu
private theorem verified3208 : checkRange 3208 2 = true := rfl
private theorem half3208 : P199PureRanges.Between (fun i => check i = true) 3208 3210 := fun _ hl hu => checked_in_range verified3208 hl hu
private theorem verified3210 : checkRange 3210 2 = true := rfl
private theorem half3210 : P199PureRanges.Between (fun i => check i = true) 3210 3212 := fun _ hl hu => checked_in_range verified3210 hl hu
private theorem verified3212 : checkRange 3212 2 = true := rfl
private theorem half3212 : P199PureRanges.Between (fun i => check i = true) 3212 3214 := fun _ hl hu => checked_in_range verified3212 hl hu
private theorem verified3214 : checkRange 3214 2 = true := rfl
private theorem half3214 : P199PureRanges.Between (fun i => check i = true) 3214 3216 := fun _ hl hu => checked_in_range verified3214 hl hu
theorem block3168 : P199PureRanges.Between (fun i => check i = true) 3168 3216 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3168 (P199PureRanges.join half3170 half3172)) (P199PureRanges.join half3174 (P199PureRanges.join half3176 half3178))) (P199PureRanges.join (P199PureRanges.join half3180 (P199PureRanges.join half3182 half3184)) (P199PureRanges.join half3186 (P199PureRanges.join half3188 half3190)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3192 (P199PureRanges.join half3194 half3196)) (P199PureRanges.join half3198 (P199PureRanges.join half3200 half3202))) (P199PureRanges.join (P199PureRanges.join half3204 (P199PureRanges.join half3206 half3208)) (P199PureRanges.join half3210 (P199PureRanges.join half3212 half3214)))))
end P199.FiniteCarry.Pure
