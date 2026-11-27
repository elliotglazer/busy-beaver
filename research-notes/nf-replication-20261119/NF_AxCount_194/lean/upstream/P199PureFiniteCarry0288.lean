module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified288 : checkRange 288 2 = true := rfl
private theorem half288 : P199PureRanges.Between (fun i => check i = true) 288 290 := fun _ hl hu => checked_in_range verified288 hl hu
private theorem verified290 : checkRange 290 2 = true := rfl
private theorem half290 : P199PureRanges.Between (fun i => check i = true) 290 292 := fun _ hl hu => checked_in_range verified290 hl hu
private theorem verified292 : checkRange 292 2 = true := rfl
private theorem half292 : P199PureRanges.Between (fun i => check i = true) 292 294 := fun _ hl hu => checked_in_range verified292 hl hu
private theorem verified294 : checkRange 294 2 = true := rfl
private theorem half294 : P199PureRanges.Between (fun i => check i = true) 294 296 := fun _ hl hu => checked_in_range verified294 hl hu
private theorem verified296 : checkRange 296 2 = true := rfl
private theorem half296 : P199PureRanges.Between (fun i => check i = true) 296 298 := fun _ hl hu => checked_in_range verified296 hl hu
private theorem verified298 : checkRange 298 2 = true := rfl
private theorem half298 : P199PureRanges.Between (fun i => check i = true) 298 300 := fun _ hl hu => checked_in_range verified298 hl hu
private theorem verified300 : checkRange 300 2 = true := rfl
private theorem half300 : P199PureRanges.Between (fun i => check i = true) 300 302 := fun _ hl hu => checked_in_range verified300 hl hu
private theorem verified302 : checkRange 302 2 = true := rfl
private theorem half302 : P199PureRanges.Between (fun i => check i = true) 302 304 := fun _ hl hu => checked_in_range verified302 hl hu
private theorem verified304 : checkRange 304 2 = true := rfl
private theorem half304 : P199PureRanges.Between (fun i => check i = true) 304 306 := fun _ hl hu => checked_in_range verified304 hl hu
private theorem verified306 : checkRange 306 2 = true := rfl
private theorem half306 : P199PureRanges.Between (fun i => check i = true) 306 308 := fun _ hl hu => checked_in_range verified306 hl hu
private theorem verified308 : checkRange 308 2 = true := rfl
private theorem half308 : P199PureRanges.Between (fun i => check i = true) 308 310 := fun _ hl hu => checked_in_range verified308 hl hu
private theorem verified310 : checkRange 310 2 = true := rfl
private theorem half310 : P199PureRanges.Between (fun i => check i = true) 310 312 := fun _ hl hu => checked_in_range verified310 hl hu
private theorem verified312 : checkRange 312 2 = true := rfl
private theorem half312 : P199PureRanges.Between (fun i => check i = true) 312 314 := fun _ hl hu => checked_in_range verified312 hl hu
private theorem verified314 : checkRange 314 2 = true := rfl
private theorem half314 : P199PureRanges.Between (fun i => check i = true) 314 316 := fun _ hl hu => checked_in_range verified314 hl hu
private theorem verified316 : checkRange 316 2 = true := rfl
private theorem half316 : P199PureRanges.Between (fun i => check i = true) 316 318 := fun _ hl hu => checked_in_range verified316 hl hu
private theorem verified318 : checkRange 318 2 = true := rfl
private theorem half318 : P199PureRanges.Between (fun i => check i = true) 318 320 := fun _ hl hu => checked_in_range verified318 hl hu
private theorem verified320 : checkRange 320 2 = true := rfl
private theorem half320 : P199PureRanges.Between (fun i => check i = true) 320 322 := fun _ hl hu => checked_in_range verified320 hl hu
private theorem verified322 : checkRange 322 2 = true := rfl
private theorem half322 : P199PureRanges.Between (fun i => check i = true) 322 324 := fun _ hl hu => checked_in_range verified322 hl hu
private theorem verified324 : checkRange 324 2 = true := rfl
private theorem half324 : P199PureRanges.Between (fun i => check i = true) 324 326 := fun _ hl hu => checked_in_range verified324 hl hu
private theorem verified326 : checkRange 326 2 = true := rfl
private theorem half326 : P199PureRanges.Between (fun i => check i = true) 326 328 := fun _ hl hu => checked_in_range verified326 hl hu
private theorem verified328 : checkRange 328 2 = true := rfl
private theorem half328 : P199PureRanges.Between (fun i => check i = true) 328 330 := fun _ hl hu => checked_in_range verified328 hl hu
private theorem verified330 : checkRange 330 2 = true := rfl
private theorem half330 : P199PureRanges.Between (fun i => check i = true) 330 332 := fun _ hl hu => checked_in_range verified330 hl hu
private theorem verified332 : checkRange 332 2 = true := rfl
private theorem half332 : P199PureRanges.Between (fun i => check i = true) 332 334 := fun _ hl hu => checked_in_range verified332 hl hu
private theorem verified334 : checkRange 334 2 = true := rfl
private theorem half334 : P199PureRanges.Between (fun i => check i = true) 334 336 := fun _ hl hu => checked_in_range verified334 hl hu
theorem block288 : P199PureRanges.Between (fun i => check i = true) 288 336 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half288 (P199PureRanges.join half290 half292)) (P199PureRanges.join half294 (P199PureRanges.join half296 half298))) (P199PureRanges.join (P199PureRanges.join half300 (P199PureRanges.join half302 half304)) (P199PureRanges.join half306 (P199PureRanges.join half308 half310)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half312 (P199PureRanges.join half314 half316)) (P199PureRanges.join half318 (P199PureRanges.join half320 half322))) (P199PureRanges.join (P199PureRanges.join half324 (P199PureRanges.join half326 half328)) (P199PureRanges.join half330 (P199PureRanges.join half332 half334)))))
end P199.FiniteCarry.Pure
