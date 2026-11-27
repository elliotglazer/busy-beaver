module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified288 : checkRange 288 4 = true := rfl
private theorem half288 : P199PureRanges.Between (fun i => check i = true) 288 292 := fun _ hl hu => checked_in_range verified288 hl hu
private theorem verified292 : checkRange 292 4 = true := rfl
private theorem half292 : P199PureRanges.Between (fun i => check i = true) 292 296 := fun _ hl hu => checked_in_range verified292 hl hu
private theorem verified296 : checkRange 296 4 = true := rfl
private theorem half296 : P199PureRanges.Between (fun i => check i = true) 296 300 := fun _ hl hu => checked_in_range verified296 hl hu
private theorem verified300 : checkRange 300 4 = true := rfl
private theorem half300 : P199PureRanges.Between (fun i => check i = true) 300 304 := fun _ hl hu => checked_in_range verified300 hl hu
private theorem verified304 : checkRange 304 4 = true := rfl
private theorem half304 : P199PureRanges.Between (fun i => check i = true) 304 308 := fun _ hl hu => checked_in_range verified304 hl hu
private theorem verified308 : checkRange 308 4 = true := rfl
private theorem half308 : P199PureRanges.Between (fun i => check i = true) 308 312 := fun _ hl hu => checked_in_range verified308 hl hu
private theorem verified312 : checkRange 312 4 = true := rfl
private theorem half312 : P199PureRanges.Between (fun i => check i = true) 312 316 := fun _ hl hu => checked_in_range verified312 hl hu
private theorem verified316 : checkRange 316 4 = true := rfl
private theorem half316 : P199PureRanges.Between (fun i => check i = true) 316 320 := fun _ hl hu => checked_in_range verified316 hl hu
private theorem verified320 : checkRange 320 4 = true := rfl
private theorem half320 : P199PureRanges.Between (fun i => check i = true) 320 324 := fun _ hl hu => checked_in_range verified320 hl hu
private theorem verified324 : checkRange 324 4 = true := rfl
private theorem half324 : P199PureRanges.Between (fun i => check i = true) 324 328 := fun _ hl hu => checked_in_range verified324 hl hu
private theorem verified328 : checkRange 328 4 = true := rfl
private theorem half328 : P199PureRanges.Between (fun i => check i = true) 328 332 := fun _ hl hu => checked_in_range verified328 hl hu
private theorem verified332 : checkRange 332 4 = true := rfl
private theorem half332 : P199PureRanges.Between (fun i => check i = true) 332 336 := fun _ hl hu => checked_in_range verified332 hl hu
theorem block288 : P199PureRanges.Between (fun i => check i = true) 288 336 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half288 (P199PureRanges.join half292 half296)) (P199PureRanges.join half300 (P199PureRanges.join half304 half308))) (P199PureRanges.join (P199PureRanges.join half312 (P199PureRanges.join half316 half320)) (P199PureRanges.join half324 (P199PureRanges.join half328 half332))))
end P199.ArithmeticReturn.Pure
