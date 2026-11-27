module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified3168 : checkRange 3168 4 = true := rfl
private theorem half3168 : P200PureRanges.Between (fun i => check i = true) 3168 3172 := fun _ hl hu => checked_in_range verified3168 hl hu
private theorem verified3172 : checkRange 3172 4 = true := rfl
private theorem half3172 : P200PureRanges.Between (fun i => check i = true) 3172 3176 := fun _ hl hu => checked_in_range verified3172 hl hu
private theorem verified3176 : checkRange 3176 4 = true := rfl
private theorem half3176 : P200PureRanges.Between (fun i => check i = true) 3176 3180 := fun _ hl hu => checked_in_range verified3176 hl hu
private theorem verified3180 : checkRange 3180 4 = true := rfl
private theorem half3180 : P200PureRanges.Between (fun i => check i = true) 3180 3184 := fun _ hl hu => checked_in_range verified3180 hl hu
private theorem verified3184 : checkRange 3184 4 = true := rfl
private theorem half3184 : P200PureRanges.Between (fun i => check i = true) 3184 3188 := fun _ hl hu => checked_in_range verified3184 hl hu
private theorem verified3188 : checkRange 3188 4 = true := rfl
private theorem half3188 : P200PureRanges.Between (fun i => check i = true) 3188 3192 := fun _ hl hu => checked_in_range verified3188 hl hu
private theorem verified3192 : checkRange 3192 4 = true := rfl
private theorem half3192 : P200PureRanges.Between (fun i => check i = true) 3192 3196 := fun _ hl hu => checked_in_range verified3192 hl hu
private theorem verified3196 : checkRange 3196 4 = true := rfl
private theorem half3196 : P200PureRanges.Between (fun i => check i = true) 3196 3200 := fun _ hl hu => checked_in_range verified3196 hl hu
private theorem verified3200 : checkRange 3200 4 = true := rfl
private theorem half3200 : P200PureRanges.Between (fun i => check i = true) 3200 3204 := fun _ hl hu => checked_in_range verified3200 hl hu
private theorem verified3204 : checkRange 3204 4 = true := rfl
private theorem half3204 : P200PureRanges.Between (fun i => check i = true) 3204 3208 := fun _ hl hu => checked_in_range verified3204 hl hu
private theorem verified3208 : checkRange 3208 4 = true := rfl
private theorem half3208 : P200PureRanges.Between (fun i => check i = true) 3208 3212 := fun _ hl hu => checked_in_range verified3208 hl hu
private theorem verified3212 : checkRange 3212 4 = true := rfl
private theorem half3212 : P200PureRanges.Between (fun i => check i = true) 3212 3216 := fun _ hl hu => checked_in_range verified3212 hl hu
theorem block3168 : P200PureRanges.Between (fun i => check i = true) 3168 3216 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half3168 (P200PureRanges.join half3172 half3176)) (P200PureRanges.join half3180 (P200PureRanges.join half3184 half3188))) (P200PureRanges.join (P200PureRanges.join half3192 (P200PureRanges.join half3196 half3200)) (P200PureRanges.join half3204 (P200PureRanges.join half3208 half3212))))
end P200.ArithmeticReturn.Pure
