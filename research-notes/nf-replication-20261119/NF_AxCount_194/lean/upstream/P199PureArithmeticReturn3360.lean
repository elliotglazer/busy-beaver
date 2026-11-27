module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified3360 : checkRange 3360 4 = true := rfl
private theorem half3360 : P199PureRanges.Between (fun i => check i = true) 3360 3364 := fun _ hl hu => checked_in_range verified3360 hl hu
private theorem verified3364 : checkRange 3364 4 = true := rfl
private theorem half3364 : P199PureRanges.Between (fun i => check i = true) 3364 3368 := fun _ hl hu => checked_in_range verified3364 hl hu
private theorem verified3368 : checkRange 3368 4 = true := rfl
private theorem half3368 : P199PureRanges.Between (fun i => check i = true) 3368 3372 := fun _ hl hu => checked_in_range verified3368 hl hu
private theorem verified3372 : checkRange 3372 4 = true := rfl
private theorem half3372 : P199PureRanges.Between (fun i => check i = true) 3372 3376 := fun _ hl hu => checked_in_range verified3372 hl hu
private theorem verified3376 : checkRange 3376 4 = true := rfl
private theorem half3376 : P199PureRanges.Between (fun i => check i = true) 3376 3380 := fun _ hl hu => checked_in_range verified3376 hl hu
private theorem verified3380 : checkRange 3380 4 = true := rfl
private theorem half3380 : P199PureRanges.Between (fun i => check i = true) 3380 3384 := fun _ hl hu => checked_in_range verified3380 hl hu
private theorem verified3384 : checkRange 3384 4 = true := rfl
private theorem half3384 : P199PureRanges.Between (fun i => check i = true) 3384 3388 := fun _ hl hu => checked_in_range verified3384 hl hu
private theorem verified3388 : checkRange 3388 4 = true := rfl
private theorem half3388 : P199PureRanges.Between (fun i => check i = true) 3388 3392 := fun _ hl hu => checked_in_range verified3388 hl hu
private theorem verified3392 : checkRange 3392 4 = true := rfl
private theorem half3392 : P199PureRanges.Between (fun i => check i = true) 3392 3396 := fun _ hl hu => checked_in_range verified3392 hl hu
private theorem verified3396 : checkRange 3396 4 = true := rfl
private theorem half3396 : P199PureRanges.Between (fun i => check i = true) 3396 3400 := fun _ hl hu => checked_in_range verified3396 hl hu
private theorem verified3400 : checkRange 3400 4 = true := rfl
private theorem half3400 : P199PureRanges.Between (fun i => check i = true) 3400 3404 := fun _ hl hu => checked_in_range verified3400 hl hu
private theorem verified3404 : checkRange 3404 4 = true := rfl
private theorem half3404 : P199PureRanges.Between (fun i => check i = true) 3404 3408 := fun _ hl hu => checked_in_range verified3404 hl hu
theorem block3360 : P199PureRanges.Between (fun i => check i = true) 3360 3408 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3360 (P199PureRanges.join half3364 half3368)) (P199PureRanges.join half3372 (P199PureRanges.join half3376 half3380))) (P199PureRanges.join (P199PureRanges.join half3384 (P199PureRanges.join half3388 half3392)) (P199PureRanges.join half3396 (P199PureRanges.join half3400 half3404))))
end P199.ArithmeticReturn.Pure
