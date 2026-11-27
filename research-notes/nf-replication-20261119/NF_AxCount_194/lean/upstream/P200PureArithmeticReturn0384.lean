module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified384 : checkRange 384 4 = true := rfl
private theorem half384 : P200PureRanges.Between (fun i => check i = true) 384 388 := fun _ hl hu => checked_in_range verified384 hl hu
private theorem verified388 : checkRange 388 4 = true := rfl
private theorem half388 : P200PureRanges.Between (fun i => check i = true) 388 392 := fun _ hl hu => checked_in_range verified388 hl hu
private theorem verified392 : checkRange 392 4 = true := rfl
private theorem half392 : P200PureRanges.Between (fun i => check i = true) 392 396 := fun _ hl hu => checked_in_range verified392 hl hu
private theorem verified396 : checkRange 396 4 = true := rfl
private theorem half396 : P200PureRanges.Between (fun i => check i = true) 396 400 := fun _ hl hu => checked_in_range verified396 hl hu
private theorem verified400 : checkRange 400 4 = true := rfl
private theorem half400 : P200PureRanges.Between (fun i => check i = true) 400 404 := fun _ hl hu => checked_in_range verified400 hl hu
private theorem verified404 : checkRange 404 4 = true := rfl
private theorem half404 : P200PureRanges.Between (fun i => check i = true) 404 408 := fun _ hl hu => checked_in_range verified404 hl hu
private theorem verified408 : checkRange 408 4 = true := rfl
private theorem half408 : P200PureRanges.Between (fun i => check i = true) 408 412 := fun _ hl hu => checked_in_range verified408 hl hu
private theorem verified412 : checkRange 412 4 = true := rfl
private theorem half412 : P200PureRanges.Between (fun i => check i = true) 412 416 := fun _ hl hu => checked_in_range verified412 hl hu
private theorem verified416 : checkRange 416 4 = true := rfl
private theorem half416 : P200PureRanges.Between (fun i => check i = true) 416 420 := fun _ hl hu => checked_in_range verified416 hl hu
private theorem verified420 : checkRange 420 4 = true := rfl
private theorem half420 : P200PureRanges.Between (fun i => check i = true) 420 424 := fun _ hl hu => checked_in_range verified420 hl hu
private theorem verified424 : checkRange 424 4 = true := rfl
private theorem half424 : P200PureRanges.Between (fun i => check i = true) 424 428 := fun _ hl hu => checked_in_range verified424 hl hu
private theorem verified428 : checkRange 428 4 = true := rfl
private theorem half428 : P200PureRanges.Between (fun i => check i = true) 428 432 := fun _ hl hu => checked_in_range verified428 hl hu
theorem block384 : P200PureRanges.Between (fun i => check i = true) 384 432 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half384 (P200PureRanges.join half388 half392)) (P200PureRanges.join half396 (P200PureRanges.join half400 half404))) (P200PureRanges.join (P200PureRanges.join half408 (P200PureRanges.join half412 half416)) (P200PureRanges.join half420 (P200PureRanges.join half424 half428))))
end P200.ArithmeticReturn.Pure
