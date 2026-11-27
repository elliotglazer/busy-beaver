module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified3264 : checkRange 3264 4 = true := rfl
private theorem half3264 : P200PureRanges.Between (fun i => check i = true) 3264 3268 := fun _ hl hu => checked_in_range verified3264 hl hu
private theorem verified3268 : checkRange 3268 4 = true := rfl
private theorem half3268 : P200PureRanges.Between (fun i => check i = true) 3268 3272 := fun _ hl hu => checked_in_range verified3268 hl hu
private theorem verified3272 : checkRange 3272 4 = true := rfl
private theorem half3272 : P200PureRanges.Between (fun i => check i = true) 3272 3276 := fun _ hl hu => checked_in_range verified3272 hl hu
private theorem verified3276 : checkRange 3276 4 = true := rfl
private theorem half3276 : P200PureRanges.Between (fun i => check i = true) 3276 3280 := fun _ hl hu => checked_in_range verified3276 hl hu
private theorem verified3280 : checkRange 3280 4 = true := rfl
private theorem half3280 : P200PureRanges.Between (fun i => check i = true) 3280 3284 := fun _ hl hu => checked_in_range verified3280 hl hu
private theorem verified3284 : checkRange 3284 4 = true := rfl
private theorem half3284 : P200PureRanges.Between (fun i => check i = true) 3284 3288 := fun _ hl hu => checked_in_range verified3284 hl hu
private theorem verified3288 : checkRange 3288 4 = true := rfl
private theorem half3288 : P200PureRanges.Between (fun i => check i = true) 3288 3292 := fun _ hl hu => checked_in_range verified3288 hl hu
private theorem verified3292 : checkRange 3292 4 = true := rfl
private theorem half3292 : P200PureRanges.Between (fun i => check i = true) 3292 3296 := fun _ hl hu => checked_in_range verified3292 hl hu
private theorem verified3296 : checkRange 3296 4 = true := rfl
private theorem half3296 : P200PureRanges.Between (fun i => check i = true) 3296 3300 := fun _ hl hu => checked_in_range verified3296 hl hu
private theorem verified3300 : checkRange 3300 4 = true := rfl
private theorem half3300 : P200PureRanges.Between (fun i => check i = true) 3300 3304 := fun _ hl hu => checked_in_range verified3300 hl hu
private theorem verified3304 : checkRange 3304 4 = true := rfl
private theorem half3304 : P200PureRanges.Between (fun i => check i = true) 3304 3308 := fun _ hl hu => checked_in_range verified3304 hl hu
private theorem verified3308 : checkRange 3308 4 = true := rfl
private theorem half3308 : P200PureRanges.Between (fun i => check i = true) 3308 3312 := fun _ hl hu => checked_in_range verified3308 hl hu
theorem block3264 : P200PureRanges.Between (fun i => check i = true) 3264 3312 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half3264 (P200PureRanges.join half3268 half3272)) (P200PureRanges.join half3276 (P200PureRanges.join half3280 half3284))) (P200PureRanges.join (P200PureRanges.join half3288 (P200PureRanges.join half3292 half3296)) (P200PureRanges.join half3300 (P200PureRanges.join half3304 half3308))))
end P200.ArithmeticReturn.Pure
