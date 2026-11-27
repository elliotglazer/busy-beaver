module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2352 : checkRange 2352 4 = true := rfl
private theorem half2352 : P199PureRanges.Between (fun i => check i = true) 2352 2356 := fun _ hl hu => checked_in_range verified2352 hl hu
private theorem verified2356 : checkRange 2356 4 = true := rfl
private theorem half2356 : P199PureRanges.Between (fun i => check i = true) 2356 2360 := fun _ hl hu => checked_in_range verified2356 hl hu
private theorem verified2360 : checkRange 2360 4 = true := rfl
private theorem half2360 : P199PureRanges.Between (fun i => check i = true) 2360 2364 := fun _ hl hu => checked_in_range verified2360 hl hu
private theorem verified2364 : checkRange 2364 4 = true := rfl
private theorem half2364 : P199PureRanges.Between (fun i => check i = true) 2364 2368 := fun _ hl hu => checked_in_range verified2364 hl hu
private theorem verified2368 : checkRange 2368 4 = true := rfl
private theorem half2368 : P199PureRanges.Between (fun i => check i = true) 2368 2372 := fun _ hl hu => checked_in_range verified2368 hl hu
private theorem verified2372 : checkRange 2372 4 = true := rfl
private theorem half2372 : P199PureRanges.Between (fun i => check i = true) 2372 2376 := fun _ hl hu => checked_in_range verified2372 hl hu
private theorem verified2376 : checkRange 2376 4 = true := rfl
private theorem half2376 : P199PureRanges.Between (fun i => check i = true) 2376 2380 := fun _ hl hu => checked_in_range verified2376 hl hu
private theorem verified2380 : checkRange 2380 4 = true := rfl
private theorem half2380 : P199PureRanges.Between (fun i => check i = true) 2380 2384 := fun _ hl hu => checked_in_range verified2380 hl hu
private theorem verified2384 : checkRange 2384 4 = true := rfl
private theorem half2384 : P199PureRanges.Between (fun i => check i = true) 2384 2388 := fun _ hl hu => checked_in_range verified2384 hl hu
private theorem verified2388 : checkRange 2388 4 = true := rfl
private theorem half2388 : P199PureRanges.Between (fun i => check i = true) 2388 2392 := fun _ hl hu => checked_in_range verified2388 hl hu
private theorem verified2392 : checkRange 2392 4 = true := rfl
private theorem half2392 : P199PureRanges.Between (fun i => check i = true) 2392 2396 := fun _ hl hu => checked_in_range verified2392 hl hu
private theorem verified2396 : checkRange 2396 4 = true := rfl
private theorem half2396 : P199PureRanges.Between (fun i => check i = true) 2396 2400 := fun _ hl hu => checked_in_range verified2396 hl hu
theorem block2352 : P199PureRanges.Between (fun i => check i = true) 2352 2400 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2352 (P199PureRanges.join half2356 half2360)) (P199PureRanges.join half2364 (P199PureRanges.join half2368 half2372))) (P199PureRanges.join (P199PureRanges.join half2376 (P199PureRanges.join half2380 half2384)) (P199PureRanges.join half2388 (P199PureRanges.join half2392 half2396))))
end P199.ArithmeticReturn.Pure
