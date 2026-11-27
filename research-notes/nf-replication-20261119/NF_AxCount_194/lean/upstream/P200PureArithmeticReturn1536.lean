module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1536 : checkRange 1536 4 = true := rfl
private theorem half1536 : P200PureRanges.Between (fun i => check i = true) 1536 1540 := fun _ hl hu => checked_in_range verified1536 hl hu
private theorem verified1540 : checkRange 1540 4 = true := rfl
private theorem half1540 : P200PureRanges.Between (fun i => check i = true) 1540 1544 := fun _ hl hu => checked_in_range verified1540 hl hu
private theorem verified1544 : checkRange 1544 4 = true := rfl
private theorem half1544 : P200PureRanges.Between (fun i => check i = true) 1544 1548 := fun _ hl hu => checked_in_range verified1544 hl hu
private theorem verified1548 : checkRange 1548 4 = true := rfl
private theorem half1548 : P200PureRanges.Between (fun i => check i = true) 1548 1552 := fun _ hl hu => checked_in_range verified1548 hl hu
private theorem verified1552 : checkRange 1552 4 = true := rfl
private theorem half1552 : P200PureRanges.Between (fun i => check i = true) 1552 1556 := fun _ hl hu => checked_in_range verified1552 hl hu
private theorem verified1556 : checkRange 1556 4 = true := rfl
private theorem half1556 : P200PureRanges.Between (fun i => check i = true) 1556 1560 := fun _ hl hu => checked_in_range verified1556 hl hu
private theorem verified1560 : checkRange 1560 4 = true := rfl
private theorem half1560 : P200PureRanges.Between (fun i => check i = true) 1560 1564 := fun _ hl hu => checked_in_range verified1560 hl hu
private theorem verified1564 : checkRange 1564 4 = true := rfl
private theorem half1564 : P200PureRanges.Between (fun i => check i = true) 1564 1568 := fun _ hl hu => checked_in_range verified1564 hl hu
private theorem verified1568 : checkRange 1568 4 = true := rfl
private theorem half1568 : P200PureRanges.Between (fun i => check i = true) 1568 1572 := fun _ hl hu => checked_in_range verified1568 hl hu
private theorem verified1572 : checkRange 1572 4 = true := rfl
private theorem half1572 : P200PureRanges.Between (fun i => check i = true) 1572 1576 := fun _ hl hu => checked_in_range verified1572 hl hu
private theorem verified1576 : checkRange 1576 4 = true := rfl
private theorem half1576 : P200PureRanges.Between (fun i => check i = true) 1576 1580 := fun _ hl hu => checked_in_range verified1576 hl hu
private theorem verified1580 : checkRange 1580 4 = true := rfl
private theorem half1580 : P200PureRanges.Between (fun i => check i = true) 1580 1584 := fun _ hl hu => checked_in_range verified1580 hl hu
theorem block1536 : P200PureRanges.Between (fun i => check i = true) 1536 1584 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1536 (P200PureRanges.join half1540 half1544)) (P200PureRanges.join half1548 (P200PureRanges.join half1552 half1556))) (P200PureRanges.join (P200PureRanges.join half1560 (P200PureRanges.join half1564 half1568)) (P200PureRanges.join half1572 (P200PureRanges.join half1576 half1580))))
end P200.ArithmeticReturn.Pure
