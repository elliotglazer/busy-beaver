module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified3216 : checkRange 3216 4 = true := rfl
private theorem half3216 : P200PureRanges.Between (fun i => check i = true) 3216 3220 := fun _ hl hu => checked_in_range verified3216 hl hu
private theorem verified3220 : checkRange 3220 4 = true := rfl
private theorem half3220 : P200PureRanges.Between (fun i => check i = true) 3220 3224 := fun _ hl hu => checked_in_range verified3220 hl hu
private theorem verified3224 : checkRange 3224 4 = true := rfl
private theorem half3224 : P200PureRanges.Between (fun i => check i = true) 3224 3228 := fun _ hl hu => checked_in_range verified3224 hl hu
private theorem verified3228 : checkRange 3228 4 = true := rfl
private theorem half3228 : P200PureRanges.Between (fun i => check i = true) 3228 3232 := fun _ hl hu => checked_in_range verified3228 hl hu
private theorem verified3232 : checkRange 3232 4 = true := rfl
private theorem half3232 : P200PureRanges.Between (fun i => check i = true) 3232 3236 := fun _ hl hu => checked_in_range verified3232 hl hu
private theorem verified3236 : checkRange 3236 4 = true := rfl
private theorem half3236 : P200PureRanges.Between (fun i => check i = true) 3236 3240 := fun _ hl hu => checked_in_range verified3236 hl hu
private theorem verified3240 : checkRange 3240 4 = true := rfl
private theorem half3240 : P200PureRanges.Between (fun i => check i = true) 3240 3244 := fun _ hl hu => checked_in_range verified3240 hl hu
private theorem verified3244 : checkRange 3244 4 = true := rfl
private theorem half3244 : P200PureRanges.Between (fun i => check i = true) 3244 3248 := fun _ hl hu => checked_in_range verified3244 hl hu
private theorem verified3248 : checkRange 3248 4 = true := rfl
private theorem half3248 : P200PureRanges.Between (fun i => check i = true) 3248 3252 := fun _ hl hu => checked_in_range verified3248 hl hu
private theorem verified3252 : checkRange 3252 4 = true := rfl
private theorem half3252 : P200PureRanges.Between (fun i => check i = true) 3252 3256 := fun _ hl hu => checked_in_range verified3252 hl hu
private theorem verified3256 : checkRange 3256 4 = true := rfl
private theorem half3256 : P200PureRanges.Between (fun i => check i = true) 3256 3260 := fun _ hl hu => checked_in_range verified3256 hl hu
private theorem verified3260 : checkRange 3260 4 = true := rfl
private theorem half3260 : P200PureRanges.Between (fun i => check i = true) 3260 3264 := fun _ hl hu => checked_in_range verified3260 hl hu
theorem block3216 : P200PureRanges.Between (fun i => check i = true) 3216 3264 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half3216 (P200PureRanges.join half3220 half3224)) (P200PureRanges.join half3228 (P200PureRanges.join half3232 half3236))) (P200PureRanges.join (P200PureRanges.join half3240 (P200PureRanges.join half3244 half3248)) (P200PureRanges.join half3252 (P200PureRanges.join half3256 half3260))))
end P200.ArithmeticReturn.Pure
