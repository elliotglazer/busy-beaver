module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified336 : checkRange 336 2 = true := rfl
private theorem half336 : P199PureRanges.Between (fun i => check i = true) 336 338 := fun _ hl hu => checked_in_range verified336 hl hu
private theorem verified338 : checkRange 338 2 = true := rfl
private theorem half338 : P199PureRanges.Between (fun i => check i = true) 338 340 := fun _ hl hu => checked_in_range verified338 hl hu
private theorem verified340 : checkRange 340 2 = true := rfl
private theorem half340 : P199PureRanges.Between (fun i => check i = true) 340 342 := fun _ hl hu => checked_in_range verified340 hl hu
private theorem verified342 : checkRange 342 2 = true := rfl
private theorem half342 : P199PureRanges.Between (fun i => check i = true) 342 344 := fun _ hl hu => checked_in_range verified342 hl hu
private theorem verified344 : checkRange 344 2 = true := rfl
private theorem half344 : P199PureRanges.Between (fun i => check i = true) 344 346 := fun _ hl hu => checked_in_range verified344 hl hu
private theorem verified346 : checkRange 346 2 = true := rfl
private theorem half346 : P199PureRanges.Between (fun i => check i = true) 346 348 := fun _ hl hu => checked_in_range verified346 hl hu
private theorem verified348 : checkRange 348 2 = true := rfl
private theorem half348 : P199PureRanges.Between (fun i => check i = true) 348 350 := fun _ hl hu => checked_in_range verified348 hl hu
private theorem verified350 : checkRange 350 2 = true := rfl
private theorem half350 : P199PureRanges.Between (fun i => check i = true) 350 352 := fun _ hl hu => checked_in_range verified350 hl hu
private theorem verified352 : checkRange 352 2 = true := rfl
private theorem half352 : P199PureRanges.Between (fun i => check i = true) 352 354 := fun _ hl hu => checked_in_range verified352 hl hu
private theorem verified354 : checkRange 354 2 = true := rfl
private theorem half354 : P199PureRanges.Between (fun i => check i = true) 354 356 := fun _ hl hu => checked_in_range verified354 hl hu
private theorem verified356 : checkRange 356 2 = true := rfl
private theorem half356 : P199PureRanges.Between (fun i => check i = true) 356 358 := fun _ hl hu => checked_in_range verified356 hl hu
private theorem verified358 : checkRange 358 2 = true := rfl
private theorem half358 : P199PureRanges.Between (fun i => check i = true) 358 360 := fun _ hl hu => checked_in_range verified358 hl hu
private theorem verified360 : checkRange 360 2 = true := rfl
private theorem half360 : P199PureRanges.Between (fun i => check i = true) 360 362 := fun _ hl hu => checked_in_range verified360 hl hu
private theorem verified362 : checkRange 362 2 = true := rfl
private theorem half362 : P199PureRanges.Between (fun i => check i = true) 362 364 := fun _ hl hu => checked_in_range verified362 hl hu
private theorem verified364 : checkRange 364 2 = true := rfl
private theorem half364 : P199PureRanges.Between (fun i => check i = true) 364 366 := fun _ hl hu => checked_in_range verified364 hl hu
private theorem verified366 : checkRange 366 2 = true := rfl
private theorem half366 : P199PureRanges.Between (fun i => check i = true) 366 368 := fun _ hl hu => checked_in_range verified366 hl hu
private theorem verified368 : checkRange 368 2 = true := rfl
private theorem half368 : P199PureRanges.Between (fun i => check i = true) 368 370 := fun _ hl hu => checked_in_range verified368 hl hu
private theorem verified370 : checkRange 370 2 = true := rfl
private theorem half370 : P199PureRanges.Between (fun i => check i = true) 370 372 := fun _ hl hu => checked_in_range verified370 hl hu
private theorem verified372 : checkRange 372 2 = true := rfl
private theorem half372 : P199PureRanges.Between (fun i => check i = true) 372 374 := fun _ hl hu => checked_in_range verified372 hl hu
private theorem verified374 : checkRange 374 2 = true := rfl
private theorem half374 : P199PureRanges.Between (fun i => check i = true) 374 376 := fun _ hl hu => checked_in_range verified374 hl hu
private theorem verified376 : checkRange 376 2 = true := rfl
private theorem half376 : P199PureRanges.Between (fun i => check i = true) 376 378 := fun _ hl hu => checked_in_range verified376 hl hu
private theorem verified378 : checkRange 378 2 = true := rfl
private theorem half378 : P199PureRanges.Between (fun i => check i = true) 378 380 := fun _ hl hu => checked_in_range verified378 hl hu
private theorem verified380 : checkRange 380 2 = true := rfl
private theorem half380 : P199PureRanges.Between (fun i => check i = true) 380 382 := fun _ hl hu => checked_in_range verified380 hl hu
private theorem verified382 : checkRange 382 2 = true := rfl
private theorem half382 : P199PureRanges.Between (fun i => check i = true) 382 384 := fun _ hl hu => checked_in_range verified382 hl hu
theorem block336 : P199PureRanges.Between (fun i => check i = true) 336 384 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half336 (P199PureRanges.join half338 half340)) (P199PureRanges.join half342 (P199PureRanges.join half344 half346))) (P199PureRanges.join (P199PureRanges.join half348 (P199PureRanges.join half350 half352)) (P199PureRanges.join half354 (P199PureRanges.join half356 half358)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half360 (P199PureRanges.join half362 half364)) (P199PureRanges.join half366 (P199PureRanges.join half368 half370))) (P199PureRanges.join (P199PureRanges.join half372 (P199PureRanges.join half374 half376)) (P199PureRanges.join half378 (P199PureRanges.join half380 half382)))))
end P199.FiniteCarry.Pure
