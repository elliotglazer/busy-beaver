module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2304 : checkRange 2304 2 = true := rfl
private theorem half2304 : P199PureRanges.Between (fun i => check i = true) 2304 2306 := fun _ hl hu => checked_in_range verified2304 hl hu
private theorem verified2306 : checkRange 2306 2 = true := rfl
private theorem half2306 : P199PureRanges.Between (fun i => check i = true) 2306 2308 := fun _ hl hu => checked_in_range verified2306 hl hu
private theorem verified2308 : checkRange 2308 2 = true := rfl
private theorem half2308 : P199PureRanges.Between (fun i => check i = true) 2308 2310 := fun _ hl hu => checked_in_range verified2308 hl hu
private theorem verified2310 : checkRange 2310 2 = true := rfl
private theorem half2310 : P199PureRanges.Between (fun i => check i = true) 2310 2312 := fun _ hl hu => checked_in_range verified2310 hl hu
private theorem verified2312 : checkRange 2312 2 = true := rfl
private theorem half2312 : P199PureRanges.Between (fun i => check i = true) 2312 2314 := fun _ hl hu => checked_in_range verified2312 hl hu
private theorem verified2314 : checkRange 2314 2 = true := rfl
private theorem half2314 : P199PureRanges.Between (fun i => check i = true) 2314 2316 := fun _ hl hu => checked_in_range verified2314 hl hu
private theorem verified2316 : checkRange 2316 2 = true := rfl
private theorem half2316 : P199PureRanges.Between (fun i => check i = true) 2316 2318 := fun _ hl hu => checked_in_range verified2316 hl hu
private theorem verified2318 : checkRange 2318 2 = true := rfl
private theorem half2318 : P199PureRanges.Between (fun i => check i = true) 2318 2320 := fun _ hl hu => checked_in_range verified2318 hl hu
private theorem verified2320 : checkRange 2320 2 = true := rfl
private theorem half2320 : P199PureRanges.Between (fun i => check i = true) 2320 2322 := fun _ hl hu => checked_in_range verified2320 hl hu
private theorem verified2322 : checkRange 2322 2 = true := rfl
private theorem half2322 : P199PureRanges.Between (fun i => check i = true) 2322 2324 := fun _ hl hu => checked_in_range verified2322 hl hu
private theorem verified2324 : checkRange 2324 2 = true := rfl
private theorem half2324 : P199PureRanges.Between (fun i => check i = true) 2324 2326 := fun _ hl hu => checked_in_range verified2324 hl hu
private theorem verified2326 : checkRange 2326 2 = true := rfl
private theorem half2326 : P199PureRanges.Between (fun i => check i = true) 2326 2328 := fun _ hl hu => checked_in_range verified2326 hl hu
private theorem verified2328 : checkRange 2328 2 = true := rfl
private theorem half2328 : P199PureRanges.Between (fun i => check i = true) 2328 2330 := fun _ hl hu => checked_in_range verified2328 hl hu
private theorem verified2330 : checkRange 2330 2 = true := rfl
private theorem half2330 : P199PureRanges.Between (fun i => check i = true) 2330 2332 := fun _ hl hu => checked_in_range verified2330 hl hu
private theorem verified2332 : checkRange 2332 2 = true := rfl
private theorem half2332 : P199PureRanges.Between (fun i => check i = true) 2332 2334 := fun _ hl hu => checked_in_range verified2332 hl hu
private theorem verified2334 : checkRange 2334 2 = true := rfl
private theorem half2334 : P199PureRanges.Between (fun i => check i = true) 2334 2336 := fun _ hl hu => checked_in_range verified2334 hl hu
private theorem verified2336 : checkRange 2336 2 = true := rfl
private theorem half2336 : P199PureRanges.Between (fun i => check i = true) 2336 2338 := fun _ hl hu => checked_in_range verified2336 hl hu
private theorem verified2338 : checkRange 2338 2 = true := rfl
private theorem half2338 : P199PureRanges.Between (fun i => check i = true) 2338 2340 := fun _ hl hu => checked_in_range verified2338 hl hu
private theorem verified2340 : checkRange 2340 2 = true := rfl
private theorem half2340 : P199PureRanges.Between (fun i => check i = true) 2340 2342 := fun _ hl hu => checked_in_range verified2340 hl hu
private theorem verified2342 : checkRange 2342 2 = true := rfl
private theorem half2342 : P199PureRanges.Between (fun i => check i = true) 2342 2344 := fun _ hl hu => checked_in_range verified2342 hl hu
private theorem verified2344 : checkRange 2344 2 = true := rfl
private theorem half2344 : P199PureRanges.Between (fun i => check i = true) 2344 2346 := fun _ hl hu => checked_in_range verified2344 hl hu
private theorem verified2346 : checkRange 2346 2 = true := rfl
private theorem half2346 : P199PureRanges.Between (fun i => check i = true) 2346 2348 := fun _ hl hu => checked_in_range verified2346 hl hu
private theorem verified2348 : checkRange 2348 2 = true := rfl
private theorem half2348 : P199PureRanges.Between (fun i => check i = true) 2348 2350 := fun _ hl hu => checked_in_range verified2348 hl hu
private theorem verified2350 : checkRange 2350 2 = true := rfl
private theorem half2350 : P199PureRanges.Between (fun i => check i = true) 2350 2352 := fun _ hl hu => checked_in_range verified2350 hl hu
theorem block2304 : P199PureRanges.Between (fun i => check i = true) 2304 2352 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2304 (P199PureRanges.join half2306 half2308)) (P199PureRanges.join half2310 (P199PureRanges.join half2312 half2314))) (P199PureRanges.join (P199PureRanges.join half2316 (P199PureRanges.join half2318 half2320)) (P199PureRanges.join half2322 (P199PureRanges.join half2324 half2326)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2328 (P199PureRanges.join half2330 half2332)) (P199PureRanges.join half2334 (P199PureRanges.join half2336 half2338))) (P199PureRanges.join (P199PureRanges.join half2340 (P199PureRanges.join half2342 half2344)) (P199PureRanges.join half2346 (P199PureRanges.join half2348 half2350)))))
end P199.FiniteCarry.Pure
