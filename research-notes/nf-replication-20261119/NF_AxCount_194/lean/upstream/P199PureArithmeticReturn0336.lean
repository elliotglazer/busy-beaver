module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified336 : checkRange 336 4 = true := rfl
private theorem half336 : P199PureRanges.Between (fun i => check i = true) 336 340 := fun _ hl hu => checked_in_range verified336 hl hu
private theorem verified340 : checkRange 340 4 = true := rfl
private theorem half340 : P199PureRanges.Between (fun i => check i = true) 340 344 := fun _ hl hu => checked_in_range verified340 hl hu
private theorem verified344 : checkRange 344 4 = true := rfl
private theorem half344 : P199PureRanges.Between (fun i => check i = true) 344 348 := fun _ hl hu => checked_in_range verified344 hl hu
private theorem verified348 : checkRange 348 4 = true := rfl
private theorem half348 : P199PureRanges.Between (fun i => check i = true) 348 352 := fun _ hl hu => checked_in_range verified348 hl hu
private theorem verified352 : checkRange 352 4 = true := rfl
private theorem half352 : P199PureRanges.Between (fun i => check i = true) 352 356 := fun _ hl hu => checked_in_range verified352 hl hu
private theorem verified356 : checkRange 356 4 = true := rfl
private theorem half356 : P199PureRanges.Between (fun i => check i = true) 356 360 := fun _ hl hu => checked_in_range verified356 hl hu
private theorem verified360 : checkRange 360 4 = true := rfl
private theorem half360 : P199PureRanges.Between (fun i => check i = true) 360 364 := fun _ hl hu => checked_in_range verified360 hl hu
private theorem verified364 : checkRange 364 4 = true := rfl
private theorem half364 : P199PureRanges.Between (fun i => check i = true) 364 368 := fun _ hl hu => checked_in_range verified364 hl hu
private theorem verified368 : checkRange 368 4 = true := rfl
private theorem half368 : P199PureRanges.Between (fun i => check i = true) 368 372 := fun _ hl hu => checked_in_range verified368 hl hu
private theorem verified372 : checkRange 372 4 = true := rfl
private theorem half372 : P199PureRanges.Between (fun i => check i = true) 372 376 := fun _ hl hu => checked_in_range verified372 hl hu
private theorem verified376 : checkRange 376 4 = true := rfl
private theorem half376 : P199PureRanges.Between (fun i => check i = true) 376 380 := fun _ hl hu => checked_in_range verified376 hl hu
private theorem verified380 : checkRange 380 4 = true := rfl
private theorem half380 : P199PureRanges.Between (fun i => check i = true) 380 384 := fun _ hl hu => checked_in_range verified380 hl hu
theorem block336 : P199PureRanges.Between (fun i => check i = true) 336 384 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half336 (P199PureRanges.join half340 half344)) (P199PureRanges.join half348 (P199PureRanges.join half352 half356))) (P199PureRanges.join (P199PureRanges.join half360 (P199PureRanges.join half364 half368)) (P199PureRanges.join half372 (P199PureRanges.join half376 half380))))
end P199.ArithmeticReturn.Pure
