module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified4320 : checkRange 4320 2 = true := rfl
private theorem half4320 : P199PureRanges.Between (fun i => check i = true) 4320 4322 := fun _ hl hu => checked_in_range verified4320 hl hu
private theorem verified4322 : checkRange 4322 2 = true := rfl
private theorem half4322 : P199PureRanges.Between (fun i => check i = true) 4322 4324 := fun _ hl hu => checked_in_range verified4322 hl hu
private theorem verified4324 : checkRange 4324 2 = true := rfl
private theorem half4324 : P199PureRanges.Between (fun i => check i = true) 4324 4326 := fun _ hl hu => checked_in_range verified4324 hl hu
private theorem verified4326 : checkRange 4326 2 = true := rfl
private theorem half4326 : P199PureRanges.Between (fun i => check i = true) 4326 4328 := fun _ hl hu => checked_in_range verified4326 hl hu
private theorem verified4328 : checkRange 4328 2 = true := rfl
private theorem half4328 : P199PureRanges.Between (fun i => check i = true) 4328 4330 := fun _ hl hu => checked_in_range verified4328 hl hu
private theorem verified4330 : checkRange 4330 2 = true := rfl
private theorem half4330 : P199PureRanges.Between (fun i => check i = true) 4330 4332 := fun _ hl hu => checked_in_range verified4330 hl hu
private theorem verified4332 : checkRange 4332 2 = true := rfl
private theorem half4332 : P199PureRanges.Between (fun i => check i = true) 4332 4334 := fun _ hl hu => checked_in_range verified4332 hl hu
private theorem verified4334 : checkRange 4334 2 = true := rfl
private theorem half4334 : P199PureRanges.Between (fun i => check i = true) 4334 4336 := fun _ hl hu => checked_in_range verified4334 hl hu
private theorem verified4336 : checkRange 4336 2 = true := rfl
private theorem half4336 : P199PureRanges.Between (fun i => check i = true) 4336 4338 := fun _ hl hu => checked_in_range verified4336 hl hu
private theorem verified4338 : checkRange 4338 2 = true := rfl
private theorem half4338 : P199PureRanges.Between (fun i => check i = true) 4338 4340 := fun _ hl hu => checked_in_range verified4338 hl hu
private theorem verified4340 : checkRange 4340 2 = true := rfl
private theorem half4340 : P199PureRanges.Between (fun i => check i = true) 4340 4342 := fun _ hl hu => checked_in_range verified4340 hl hu
private theorem verified4342 : checkRange 4342 2 = true := rfl
private theorem half4342 : P199PureRanges.Between (fun i => check i = true) 4342 4344 := fun _ hl hu => checked_in_range verified4342 hl hu
private theorem verified4344 : checkRange 4344 2 = true := rfl
private theorem half4344 : P199PureRanges.Between (fun i => check i = true) 4344 4346 := fun _ hl hu => checked_in_range verified4344 hl hu
private theorem verified4346 : checkRange 4346 2 = true := rfl
private theorem half4346 : P199PureRanges.Between (fun i => check i = true) 4346 4348 := fun _ hl hu => checked_in_range verified4346 hl hu
private theorem verified4348 : checkRange 4348 2 = true := rfl
private theorem half4348 : P199PureRanges.Between (fun i => check i = true) 4348 4350 := fun _ hl hu => checked_in_range verified4348 hl hu
private theorem verified4350 : checkRange 4350 2 = true := rfl
private theorem half4350 : P199PureRanges.Between (fun i => check i = true) 4350 4352 := fun _ hl hu => checked_in_range verified4350 hl hu
private theorem verified4352 : checkRange 4352 2 = true := rfl
private theorem half4352 : P199PureRanges.Between (fun i => check i = true) 4352 4354 := fun _ hl hu => checked_in_range verified4352 hl hu
private theorem verified4354 : checkRange 4354 2 = true := rfl
private theorem half4354 : P199PureRanges.Between (fun i => check i = true) 4354 4356 := fun _ hl hu => checked_in_range verified4354 hl hu
private theorem verified4356 : checkRange 4356 2 = true := rfl
private theorem half4356 : P199PureRanges.Between (fun i => check i = true) 4356 4358 := fun _ hl hu => checked_in_range verified4356 hl hu
private theorem verified4358 : checkRange 4358 2 = true := rfl
private theorem half4358 : P199PureRanges.Between (fun i => check i = true) 4358 4360 := fun _ hl hu => checked_in_range verified4358 hl hu
private theorem verified4360 : checkRange 4360 2 = true := rfl
private theorem half4360 : P199PureRanges.Between (fun i => check i = true) 4360 4362 := fun _ hl hu => checked_in_range verified4360 hl hu
private theorem verified4362 : checkRange 4362 2 = true := rfl
private theorem half4362 : P199PureRanges.Between (fun i => check i = true) 4362 4364 := fun _ hl hu => checked_in_range verified4362 hl hu
private theorem verified4364 : checkRange 4364 2 = true := rfl
private theorem half4364 : P199PureRanges.Between (fun i => check i = true) 4364 4366 := fun _ hl hu => checked_in_range verified4364 hl hu
private theorem verified4366 : checkRange 4366 2 = true := rfl
private theorem half4366 : P199PureRanges.Between (fun i => check i = true) 4366 4368 := fun _ hl hu => checked_in_range verified4366 hl hu
theorem block4320 : P199PureRanges.Between (fun i => check i = true) 4320 4368 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4320 (P199PureRanges.join half4322 half4324)) (P199PureRanges.join half4326 (P199PureRanges.join half4328 half4330))) (P199PureRanges.join (P199PureRanges.join half4332 (P199PureRanges.join half4334 half4336)) (P199PureRanges.join half4338 (P199PureRanges.join half4340 half4342)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4344 (P199PureRanges.join half4346 half4348)) (P199PureRanges.join half4350 (P199PureRanges.join half4352 half4354))) (P199PureRanges.join (P199PureRanges.join half4356 (P199PureRanges.join half4358 half4360)) (P199PureRanges.join half4362 (P199PureRanges.join half4364 half4366)))))
end P199.FiniteCarry.Pure
