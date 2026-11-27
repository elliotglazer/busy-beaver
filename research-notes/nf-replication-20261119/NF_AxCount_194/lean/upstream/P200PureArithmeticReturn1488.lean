module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1488 : checkRange 1488 4 = true := rfl
private theorem half1488 : P200PureRanges.Between (fun i => check i = true) 1488 1492 := fun _ hl hu => checked_in_range verified1488 hl hu
private theorem verified1492 : checkRange 1492 4 = true := rfl
private theorem half1492 : P200PureRanges.Between (fun i => check i = true) 1492 1496 := fun _ hl hu => checked_in_range verified1492 hl hu
private theorem verified1496 : checkRange 1496 4 = true := rfl
private theorem half1496 : P200PureRanges.Between (fun i => check i = true) 1496 1500 := fun _ hl hu => checked_in_range verified1496 hl hu
private theorem verified1500 : checkRange 1500 4 = true := rfl
private theorem half1500 : P200PureRanges.Between (fun i => check i = true) 1500 1504 := fun _ hl hu => checked_in_range verified1500 hl hu
private theorem verified1504 : checkRange 1504 4 = true := rfl
private theorem half1504 : P200PureRanges.Between (fun i => check i = true) 1504 1508 := fun _ hl hu => checked_in_range verified1504 hl hu
private theorem verified1508 : checkRange 1508 4 = true := rfl
private theorem half1508 : P200PureRanges.Between (fun i => check i = true) 1508 1512 := fun _ hl hu => checked_in_range verified1508 hl hu
private theorem verified1512 : checkRange 1512 4 = true := rfl
private theorem half1512 : P200PureRanges.Between (fun i => check i = true) 1512 1516 := fun _ hl hu => checked_in_range verified1512 hl hu
private theorem verified1516 : checkRange 1516 4 = true := rfl
private theorem half1516 : P200PureRanges.Between (fun i => check i = true) 1516 1520 := fun _ hl hu => checked_in_range verified1516 hl hu
private theorem verified1520 : checkRange 1520 4 = true := rfl
private theorem half1520 : P200PureRanges.Between (fun i => check i = true) 1520 1524 := fun _ hl hu => checked_in_range verified1520 hl hu
private theorem verified1524 : checkRange 1524 4 = true := rfl
private theorem half1524 : P200PureRanges.Between (fun i => check i = true) 1524 1528 := fun _ hl hu => checked_in_range verified1524 hl hu
private theorem verified1528 : checkRange 1528 4 = true := rfl
private theorem half1528 : P200PureRanges.Between (fun i => check i = true) 1528 1532 := fun _ hl hu => checked_in_range verified1528 hl hu
private theorem verified1532 : checkRange 1532 4 = true := rfl
private theorem half1532 : P200PureRanges.Between (fun i => check i = true) 1532 1536 := fun _ hl hu => checked_in_range verified1532 hl hu
theorem block1488 : P200PureRanges.Between (fun i => check i = true) 1488 1536 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1488 (P200PureRanges.join half1492 half1496)) (P200PureRanges.join half1500 (P200PureRanges.join half1504 half1508))) (P200PureRanges.join (P200PureRanges.join half1512 (P200PureRanges.join half1516 half1520)) (P200PureRanges.join half1524 (P200PureRanges.join half1528 half1532))))
end P200.ArithmeticReturn.Pure
