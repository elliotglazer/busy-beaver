module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified384 : checkRange 384 2 = true := rfl
private theorem half384 : P199PureRanges.Between (fun i => check i = true) 384 386 := fun _ hl hu => checked_in_range verified384 hl hu
private theorem verified386 : checkRange 386 2 = true := rfl
private theorem half386 : P199PureRanges.Between (fun i => check i = true) 386 388 := fun _ hl hu => checked_in_range verified386 hl hu
private theorem verified388 : checkRange 388 2 = true := rfl
private theorem half388 : P199PureRanges.Between (fun i => check i = true) 388 390 := fun _ hl hu => checked_in_range verified388 hl hu
private theorem verified390 : checkRange 390 2 = true := rfl
private theorem half390 : P199PureRanges.Between (fun i => check i = true) 390 392 := fun _ hl hu => checked_in_range verified390 hl hu
private theorem verified392 : checkRange 392 2 = true := rfl
private theorem half392 : P199PureRanges.Between (fun i => check i = true) 392 394 := fun _ hl hu => checked_in_range verified392 hl hu
private theorem verified394 : checkRange 394 2 = true := rfl
private theorem half394 : P199PureRanges.Between (fun i => check i = true) 394 396 := fun _ hl hu => checked_in_range verified394 hl hu
private theorem verified396 : checkRange 396 2 = true := rfl
private theorem half396 : P199PureRanges.Between (fun i => check i = true) 396 398 := fun _ hl hu => checked_in_range verified396 hl hu
private theorem verified398 : checkRange 398 2 = true := rfl
private theorem half398 : P199PureRanges.Between (fun i => check i = true) 398 400 := fun _ hl hu => checked_in_range verified398 hl hu
private theorem verified400 : checkRange 400 2 = true := rfl
private theorem half400 : P199PureRanges.Between (fun i => check i = true) 400 402 := fun _ hl hu => checked_in_range verified400 hl hu
private theorem verified402 : checkRange 402 2 = true := rfl
private theorem half402 : P199PureRanges.Between (fun i => check i = true) 402 404 := fun _ hl hu => checked_in_range verified402 hl hu
private theorem verified404 : checkRange 404 2 = true := rfl
private theorem half404 : P199PureRanges.Between (fun i => check i = true) 404 406 := fun _ hl hu => checked_in_range verified404 hl hu
private theorem verified406 : checkRange 406 2 = true := rfl
private theorem half406 : P199PureRanges.Between (fun i => check i = true) 406 408 := fun _ hl hu => checked_in_range verified406 hl hu
private theorem verified408 : checkRange 408 2 = true := rfl
private theorem half408 : P199PureRanges.Between (fun i => check i = true) 408 410 := fun _ hl hu => checked_in_range verified408 hl hu
private theorem verified410 : checkRange 410 2 = true := rfl
private theorem half410 : P199PureRanges.Between (fun i => check i = true) 410 412 := fun _ hl hu => checked_in_range verified410 hl hu
private theorem verified412 : checkRange 412 2 = true := rfl
private theorem half412 : P199PureRanges.Between (fun i => check i = true) 412 414 := fun _ hl hu => checked_in_range verified412 hl hu
private theorem verified414 : checkRange 414 2 = true := rfl
private theorem half414 : P199PureRanges.Between (fun i => check i = true) 414 416 := fun _ hl hu => checked_in_range verified414 hl hu
private theorem verified416 : checkRange 416 2 = true := rfl
private theorem half416 : P199PureRanges.Between (fun i => check i = true) 416 418 := fun _ hl hu => checked_in_range verified416 hl hu
private theorem verified418 : checkRange 418 2 = true := rfl
private theorem half418 : P199PureRanges.Between (fun i => check i = true) 418 420 := fun _ hl hu => checked_in_range verified418 hl hu
private theorem verified420 : checkRange 420 2 = true := rfl
private theorem half420 : P199PureRanges.Between (fun i => check i = true) 420 422 := fun _ hl hu => checked_in_range verified420 hl hu
private theorem verified422 : checkRange 422 2 = true := rfl
private theorem half422 : P199PureRanges.Between (fun i => check i = true) 422 424 := fun _ hl hu => checked_in_range verified422 hl hu
private theorem verified424 : checkRange 424 2 = true := rfl
private theorem half424 : P199PureRanges.Between (fun i => check i = true) 424 426 := fun _ hl hu => checked_in_range verified424 hl hu
private theorem verified426 : checkRange 426 2 = true := rfl
private theorem half426 : P199PureRanges.Between (fun i => check i = true) 426 428 := fun _ hl hu => checked_in_range verified426 hl hu
private theorem verified428 : checkRange 428 2 = true := rfl
private theorem half428 : P199PureRanges.Between (fun i => check i = true) 428 430 := fun _ hl hu => checked_in_range verified428 hl hu
private theorem verified430 : checkRange 430 2 = true := rfl
private theorem half430 : P199PureRanges.Between (fun i => check i = true) 430 432 := fun _ hl hu => checked_in_range verified430 hl hu
theorem block384 : P199PureRanges.Between (fun i => check i = true) 384 432 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half384 (P199PureRanges.join half386 half388)) (P199PureRanges.join half390 (P199PureRanges.join half392 half394))) (P199PureRanges.join (P199PureRanges.join half396 (P199PureRanges.join half398 half400)) (P199PureRanges.join half402 (P199PureRanges.join half404 half406)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half408 (P199PureRanges.join half410 half412)) (P199PureRanges.join half414 (P199PureRanges.join half416 half418))) (P199PureRanges.join (P199PureRanges.join half420 (P199PureRanges.join half422 half424)) (P199PureRanges.join half426 (P199PureRanges.join half428 half430)))))
end P199.FiniteCarry.Pure
