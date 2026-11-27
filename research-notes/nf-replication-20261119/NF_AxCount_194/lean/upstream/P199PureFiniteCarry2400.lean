module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2400 : checkRange 2400 2 = true := rfl
private theorem half2400 : P199PureRanges.Between (fun i => check i = true) 2400 2402 := fun _ hl hu => checked_in_range verified2400 hl hu
private theorem verified2402 : checkRange 2402 2 = true := rfl
private theorem half2402 : P199PureRanges.Between (fun i => check i = true) 2402 2404 := fun _ hl hu => checked_in_range verified2402 hl hu
private theorem verified2404 : checkRange 2404 2 = true := rfl
private theorem half2404 : P199PureRanges.Between (fun i => check i = true) 2404 2406 := fun _ hl hu => checked_in_range verified2404 hl hu
private theorem verified2406 : checkRange 2406 2 = true := rfl
private theorem half2406 : P199PureRanges.Between (fun i => check i = true) 2406 2408 := fun _ hl hu => checked_in_range verified2406 hl hu
private theorem verified2408 : checkRange 2408 2 = true := rfl
private theorem half2408 : P199PureRanges.Between (fun i => check i = true) 2408 2410 := fun _ hl hu => checked_in_range verified2408 hl hu
private theorem verified2410 : checkRange 2410 2 = true := rfl
private theorem half2410 : P199PureRanges.Between (fun i => check i = true) 2410 2412 := fun _ hl hu => checked_in_range verified2410 hl hu
private theorem verified2412 : checkRange 2412 2 = true := rfl
private theorem half2412 : P199PureRanges.Between (fun i => check i = true) 2412 2414 := fun _ hl hu => checked_in_range verified2412 hl hu
private theorem verified2414 : checkRange 2414 2 = true := rfl
private theorem half2414 : P199PureRanges.Between (fun i => check i = true) 2414 2416 := fun _ hl hu => checked_in_range verified2414 hl hu
private theorem verified2416 : checkRange 2416 2 = true := rfl
private theorem half2416 : P199PureRanges.Between (fun i => check i = true) 2416 2418 := fun _ hl hu => checked_in_range verified2416 hl hu
private theorem verified2418 : checkRange 2418 2 = true := rfl
private theorem half2418 : P199PureRanges.Between (fun i => check i = true) 2418 2420 := fun _ hl hu => checked_in_range verified2418 hl hu
private theorem verified2420 : checkRange 2420 2 = true := rfl
private theorem half2420 : P199PureRanges.Between (fun i => check i = true) 2420 2422 := fun _ hl hu => checked_in_range verified2420 hl hu
private theorem verified2422 : checkRange 2422 2 = true := rfl
private theorem half2422 : P199PureRanges.Between (fun i => check i = true) 2422 2424 := fun _ hl hu => checked_in_range verified2422 hl hu
private theorem verified2424 : checkRange 2424 2 = true := rfl
private theorem half2424 : P199PureRanges.Between (fun i => check i = true) 2424 2426 := fun _ hl hu => checked_in_range verified2424 hl hu
private theorem verified2426 : checkRange 2426 2 = true := rfl
private theorem half2426 : P199PureRanges.Between (fun i => check i = true) 2426 2428 := fun _ hl hu => checked_in_range verified2426 hl hu
private theorem verified2428 : checkRange 2428 2 = true := rfl
private theorem half2428 : P199PureRanges.Between (fun i => check i = true) 2428 2430 := fun _ hl hu => checked_in_range verified2428 hl hu
private theorem verified2430 : checkRange 2430 2 = true := rfl
private theorem half2430 : P199PureRanges.Between (fun i => check i = true) 2430 2432 := fun _ hl hu => checked_in_range verified2430 hl hu
private theorem verified2432 : checkRange 2432 2 = true := rfl
private theorem half2432 : P199PureRanges.Between (fun i => check i = true) 2432 2434 := fun _ hl hu => checked_in_range verified2432 hl hu
private theorem verified2434 : checkRange 2434 2 = true := rfl
private theorem half2434 : P199PureRanges.Between (fun i => check i = true) 2434 2436 := fun _ hl hu => checked_in_range verified2434 hl hu
private theorem verified2436 : checkRange 2436 2 = true := rfl
private theorem half2436 : P199PureRanges.Between (fun i => check i = true) 2436 2438 := fun _ hl hu => checked_in_range verified2436 hl hu
private theorem verified2438 : checkRange 2438 2 = true := rfl
private theorem half2438 : P199PureRanges.Between (fun i => check i = true) 2438 2440 := fun _ hl hu => checked_in_range verified2438 hl hu
private theorem verified2440 : checkRange 2440 2 = true := rfl
private theorem half2440 : P199PureRanges.Between (fun i => check i = true) 2440 2442 := fun _ hl hu => checked_in_range verified2440 hl hu
private theorem verified2442 : checkRange 2442 2 = true := rfl
private theorem half2442 : P199PureRanges.Between (fun i => check i = true) 2442 2444 := fun _ hl hu => checked_in_range verified2442 hl hu
private theorem verified2444 : checkRange 2444 2 = true := rfl
private theorem half2444 : P199PureRanges.Between (fun i => check i = true) 2444 2446 := fun _ hl hu => checked_in_range verified2444 hl hu
private theorem verified2446 : checkRange 2446 2 = true := rfl
private theorem half2446 : P199PureRanges.Between (fun i => check i = true) 2446 2448 := fun _ hl hu => checked_in_range verified2446 hl hu
theorem block2400 : P199PureRanges.Between (fun i => check i = true) 2400 2448 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2400 (P199PureRanges.join half2402 half2404)) (P199PureRanges.join half2406 (P199PureRanges.join half2408 half2410))) (P199PureRanges.join (P199PureRanges.join half2412 (P199PureRanges.join half2414 half2416)) (P199PureRanges.join half2418 (P199PureRanges.join half2420 half2422)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2424 (P199PureRanges.join half2426 half2428)) (P199PureRanges.join half2430 (P199PureRanges.join half2432 half2434))) (P199PureRanges.join (P199PureRanges.join half2436 (P199PureRanges.join half2438 half2440)) (P199PureRanges.join half2442 (P199PureRanges.join half2444 half2446)))))
end P199.FiniteCarry.Pure
