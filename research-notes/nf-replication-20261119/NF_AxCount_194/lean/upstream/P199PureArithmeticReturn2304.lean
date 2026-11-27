module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2304 : checkRange 2304 4 = true := rfl
private theorem half2304 : P199PureRanges.Between (fun i => check i = true) 2304 2308 := fun _ hl hu => checked_in_range verified2304 hl hu
private theorem verified2308 : checkRange 2308 4 = true := rfl
private theorem half2308 : P199PureRanges.Between (fun i => check i = true) 2308 2312 := fun _ hl hu => checked_in_range verified2308 hl hu
private theorem verified2312 : checkRange 2312 4 = true := rfl
private theorem half2312 : P199PureRanges.Between (fun i => check i = true) 2312 2316 := fun _ hl hu => checked_in_range verified2312 hl hu
private theorem verified2316 : checkRange 2316 4 = true := rfl
private theorem half2316 : P199PureRanges.Between (fun i => check i = true) 2316 2320 := fun _ hl hu => checked_in_range verified2316 hl hu
private theorem verified2320 : checkRange 2320 4 = true := rfl
private theorem half2320 : P199PureRanges.Between (fun i => check i = true) 2320 2324 := fun _ hl hu => checked_in_range verified2320 hl hu
private theorem verified2324 : checkRange 2324 4 = true := rfl
private theorem half2324 : P199PureRanges.Between (fun i => check i = true) 2324 2328 := fun _ hl hu => checked_in_range verified2324 hl hu
private theorem verified2328 : checkRange 2328 4 = true := rfl
private theorem half2328 : P199PureRanges.Between (fun i => check i = true) 2328 2332 := fun _ hl hu => checked_in_range verified2328 hl hu
private theorem verified2332 : checkRange 2332 4 = true := rfl
private theorem half2332 : P199PureRanges.Between (fun i => check i = true) 2332 2336 := fun _ hl hu => checked_in_range verified2332 hl hu
private theorem verified2336 : checkRange 2336 4 = true := rfl
private theorem half2336 : P199PureRanges.Between (fun i => check i = true) 2336 2340 := fun _ hl hu => checked_in_range verified2336 hl hu
private theorem verified2340 : checkRange 2340 4 = true := rfl
private theorem half2340 : P199PureRanges.Between (fun i => check i = true) 2340 2344 := fun _ hl hu => checked_in_range verified2340 hl hu
private theorem verified2344 : checkRange 2344 4 = true := rfl
private theorem half2344 : P199PureRanges.Between (fun i => check i = true) 2344 2348 := fun _ hl hu => checked_in_range verified2344 hl hu
private theorem verified2348 : checkRange 2348 4 = true := rfl
private theorem half2348 : P199PureRanges.Between (fun i => check i = true) 2348 2352 := fun _ hl hu => checked_in_range verified2348 hl hu
theorem block2304 : P199PureRanges.Between (fun i => check i = true) 2304 2352 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2304 (P199PureRanges.join half2308 half2312)) (P199PureRanges.join half2316 (P199PureRanges.join half2320 half2324))) (P199PureRanges.join (P199PureRanges.join half2328 (P199PureRanges.join half2332 half2336)) (P199PureRanges.join half2340 (P199PureRanges.join half2344 half2348))))
end P199.ArithmeticReturn.Pure
