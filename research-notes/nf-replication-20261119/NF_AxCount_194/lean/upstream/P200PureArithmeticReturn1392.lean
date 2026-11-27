module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1392 : checkRange 1392 4 = true := rfl
private theorem half1392 : P200PureRanges.Between (fun i => check i = true) 1392 1396 := fun _ hl hu => checked_in_range verified1392 hl hu
private theorem verified1396 : checkRange 1396 4 = true := rfl
private theorem half1396 : P200PureRanges.Between (fun i => check i = true) 1396 1400 := fun _ hl hu => checked_in_range verified1396 hl hu
private theorem verified1400 : checkRange 1400 4 = true := rfl
private theorem half1400 : P200PureRanges.Between (fun i => check i = true) 1400 1404 := fun _ hl hu => checked_in_range verified1400 hl hu
private theorem verified1404 : checkRange 1404 4 = true := rfl
private theorem half1404 : P200PureRanges.Between (fun i => check i = true) 1404 1408 := fun _ hl hu => checked_in_range verified1404 hl hu
private theorem verified1408 : checkRange 1408 4 = true := rfl
private theorem half1408 : P200PureRanges.Between (fun i => check i = true) 1408 1412 := fun _ hl hu => checked_in_range verified1408 hl hu
private theorem verified1412 : checkRange 1412 4 = true := rfl
private theorem half1412 : P200PureRanges.Between (fun i => check i = true) 1412 1416 := fun _ hl hu => checked_in_range verified1412 hl hu
private theorem verified1416 : checkRange 1416 4 = true := rfl
private theorem half1416 : P200PureRanges.Between (fun i => check i = true) 1416 1420 := fun _ hl hu => checked_in_range verified1416 hl hu
private theorem verified1420 : checkRange 1420 4 = true := rfl
private theorem half1420 : P200PureRanges.Between (fun i => check i = true) 1420 1424 := fun _ hl hu => checked_in_range verified1420 hl hu
private theorem verified1424 : checkRange 1424 4 = true := rfl
private theorem half1424 : P200PureRanges.Between (fun i => check i = true) 1424 1428 := fun _ hl hu => checked_in_range verified1424 hl hu
private theorem verified1428 : checkRange 1428 4 = true := rfl
private theorem half1428 : P200PureRanges.Between (fun i => check i = true) 1428 1432 := fun _ hl hu => checked_in_range verified1428 hl hu
private theorem verified1432 : checkRange 1432 4 = true := rfl
private theorem half1432 : P200PureRanges.Between (fun i => check i = true) 1432 1436 := fun _ hl hu => checked_in_range verified1432 hl hu
private theorem verified1436 : checkRange 1436 4 = true := rfl
private theorem half1436 : P200PureRanges.Between (fun i => check i = true) 1436 1440 := fun _ hl hu => checked_in_range verified1436 hl hu
theorem block1392 : P200PureRanges.Between (fun i => check i = true) 1392 1440 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1392 (P200PureRanges.join half1396 half1400)) (P200PureRanges.join half1404 (P200PureRanges.join half1408 half1412))) (P200PureRanges.join (P200PureRanges.join half1416 (P200PureRanges.join half1420 half1424)) (P200PureRanges.join half1428 (P200PureRanges.join half1432 half1436))))
end P200.ArithmeticReturn.Pure
