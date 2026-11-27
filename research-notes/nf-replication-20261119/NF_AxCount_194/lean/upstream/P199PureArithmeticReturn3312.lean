module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified3312 : checkRange 3312 4 = true := rfl
private theorem half3312 : P199PureRanges.Between (fun i => check i = true) 3312 3316 := fun _ hl hu => checked_in_range verified3312 hl hu
private theorem verified3316 : checkRange 3316 4 = true := rfl
private theorem half3316 : P199PureRanges.Between (fun i => check i = true) 3316 3320 := fun _ hl hu => checked_in_range verified3316 hl hu
private theorem verified3320 : checkRange 3320 4 = true := rfl
private theorem half3320 : P199PureRanges.Between (fun i => check i = true) 3320 3324 := fun _ hl hu => checked_in_range verified3320 hl hu
private theorem verified3324 : checkRange 3324 4 = true := rfl
private theorem half3324 : P199PureRanges.Between (fun i => check i = true) 3324 3328 := fun _ hl hu => checked_in_range verified3324 hl hu
private theorem verified3328 : checkRange 3328 4 = true := rfl
private theorem half3328 : P199PureRanges.Between (fun i => check i = true) 3328 3332 := fun _ hl hu => checked_in_range verified3328 hl hu
private theorem verified3332 : checkRange 3332 4 = true := rfl
private theorem half3332 : P199PureRanges.Between (fun i => check i = true) 3332 3336 := fun _ hl hu => checked_in_range verified3332 hl hu
private theorem verified3336 : checkRange 3336 4 = true := rfl
private theorem half3336 : P199PureRanges.Between (fun i => check i = true) 3336 3340 := fun _ hl hu => checked_in_range verified3336 hl hu
private theorem verified3340 : checkRange 3340 4 = true := rfl
private theorem half3340 : P199PureRanges.Between (fun i => check i = true) 3340 3344 := fun _ hl hu => checked_in_range verified3340 hl hu
private theorem verified3344 : checkRange 3344 4 = true := rfl
private theorem half3344 : P199PureRanges.Between (fun i => check i = true) 3344 3348 := fun _ hl hu => checked_in_range verified3344 hl hu
private theorem verified3348 : checkRange 3348 4 = true := rfl
private theorem half3348 : P199PureRanges.Between (fun i => check i = true) 3348 3352 := fun _ hl hu => checked_in_range verified3348 hl hu
private theorem verified3352 : checkRange 3352 4 = true := rfl
private theorem half3352 : P199PureRanges.Between (fun i => check i = true) 3352 3356 := fun _ hl hu => checked_in_range verified3352 hl hu
private theorem verified3356 : checkRange 3356 4 = true := rfl
private theorem half3356 : P199PureRanges.Between (fun i => check i = true) 3356 3360 := fun _ hl hu => checked_in_range verified3356 hl hu
theorem block3312 : P199PureRanges.Between (fun i => check i = true) 3312 3360 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3312 (P199PureRanges.join half3316 half3320)) (P199PureRanges.join half3324 (P199PureRanges.join half3328 half3332))) (P199PureRanges.join (P199PureRanges.join half3336 (P199PureRanges.join half3340 half3344)) (P199PureRanges.join half3348 (P199PureRanges.join half3352 half3356))))
end P199.ArithmeticReturn.Pure
