module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1536 : checkRange 1536 2 = true := rfl
private theorem half1536 : P199PureRanges.Between (fun i => check i = true) 1536 1538 := fun _ hl hu => checked_in_range verified1536 hl hu
private theorem verified1538 : checkRange 1538 2 = true := rfl
private theorem half1538 : P199PureRanges.Between (fun i => check i = true) 1538 1540 := fun _ hl hu => checked_in_range verified1538 hl hu
private theorem verified1540 : checkRange 1540 2 = true := rfl
private theorem half1540 : P199PureRanges.Between (fun i => check i = true) 1540 1542 := fun _ hl hu => checked_in_range verified1540 hl hu
private theorem verified1542 : checkRange 1542 2 = true := rfl
private theorem half1542 : P199PureRanges.Between (fun i => check i = true) 1542 1544 := fun _ hl hu => checked_in_range verified1542 hl hu
private theorem verified1544 : checkRange 1544 2 = true := rfl
private theorem half1544 : P199PureRanges.Between (fun i => check i = true) 1544 1546 := fun _ hl hu => checked_in_range verified1544 hl hu
private theorem verified1546 : checkRange 1546 2 = true := rfl
private theorem half1546 : P199PureRanges.Between (fun i => check i = true) 1546 1548 := fun _ hl hu => checked_in_range verified1546 hl hu
private theorem verified1548 : checkRange 1548 2 = true := rfl
private theorem half1548 : P199PureRanges.Between (fun i => check i = true) 1548 1550 := fun _ hl hu => checked_in_range verified1548 hl hu
private theorem verified1550 : checkRange 1550 2 = true := rfl
private theorem half1550 : P199PureRanges.Between (fun i => check i = true) 1550 1552 := fun _ hl hu => checked_in_range verified1550 hl hu
private theorem verified1552 : checkRange 1552 2 = true := rfl
private theorem half1552 : P199PureRanges.Between (fun i => check i = true) 1552 1554 := fun _ hl hu => checked_in_range verified1552 hl hu
private theorem verified1554 : checkRange 1554 2 = true := rfl
private theorem half1554 : P199PureRanges.Between (fun i => check i = true) 1554 1556 := fun _ hl hu => checked_in_range verified1554 hl hu
private theorem verified1556 : checkRange 1556 2 = true := rfl
private theorem half1556 : P199PureRanges.Between (fun i => check i = true) 1556 1558 := fun _ hl hu => checked_in_range verified1556 hl hu
private theorem verified1558 : checkRange 1558 2 = true := rfl
private theorem half1558 : P199PureRanges.Between (fun i => check i = true) 1558 1560 := fun _ hl hu => checked_in_range verified1558 hl hu
private theorem verified1560 : checkRange 1560 2 = true := rfl
private theorem half1560 : P199PureRanges.Between (fun i => check i = true) 1560 1562 := fun _ hl hu => checked_in_range verified1560 hl hu
private theorem verified1562 : checkRange 1562 2 = true := rfl
private theorem half1562 : P199PureRanges.Between (fun i => check i = true) 1562 1564 := fun _ hl hu => checked_in_range verified1562 hl hu
private theorem verified1564 : checkRange 1564 2 = true := rfl
private theorem half1564 : P199PureRanges.Between (fun i => check i = true) 1564 1566 := fun _ hl hu => checked_in_range verified1564 hl hu
private theorem verified1566 : checkRange 1566 2 = true := rfl
private theorem half1566 : P199PureRanges.Between (fun i => check i = true) 1566 1568 := fun _ hl hu => checked_in_range verified1566 hl hu
private theorem verified1568 : checkRange 1568 2 = true := rfl
private theorem half1568 : P199PureRanges.Between (fun i => check i = true) 1568 1570 := fun _ hl hu => checked_in_range verified1568 hl hu
private theorem verified1570 : checkRange 1570 2 = true := rfl
private theorem half1570 : P199PureRanges.Between (fun i => check i = true) 1570 1572 := fun _ hl hu => checked_in_range verified1570 hl hu
private theorem verified1572 : checkRange 1572 2 = true := rfl
private theorem half1572 : P199PureRanges.Between (fun i => check i = true) 1572 1574 := fun _ hl hu => checked_in_range verified1572 hl hu
private theorem verified1574 : checkRange 1574 2 = true := rfl
private theorem half1574 : P199PureRanges.Between (fun i => check i = true) 1574 1576 := fun _ hl hu => checked_in_range verified1574 hl hu
private theorem verified1576 : checkRange 1576 2 = true := rfl
private theorem half1576 : P199PureRanges.Between (fun i => check i = true) 1576 1578 := fun _ hl hu => checked_in_range verified1576 hl hu
private theorem verified1578 : checkRange 1578 2 = true := rfl
private theorem half1578 : P199PureRanges.Between (fun i => check i = true) 1578 1580 := fun _ hl hu => checked_in_range verified1578 hl hu
private theorem verified1580 : checkRange 1580 2 = true := rfl
private theorem half1580 : P199PureRanges.Between (fun i => check i = true) 1580 1582 := fun _ hl hu => checked_in_range verified1580 hl hu
private theorem verified1582 : checkRange 1582 2 = true := rfl
private theorem half1582 : P199PureRanges.Between (fun i => check i = true) 1582 1584 := fun _ hl hu => checked_in_range verified1582 hl hu
theorem block1536 : P199PureRanges.Between (fun i => check i = true) 1536 1584 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1536 (P199PureRanges.join half1538 half1540)) (P199PureRanges.join half1542 (P199PureRanges.join half1544 half1546))) (P199PureRanges.join (P199PureRanges.join half1548 (P199PureRanges.join half1550 half1552)) (P199PureRanges.join half1554 (P199PureRanges.join half1556 half1558)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1560 (P199PureRanges.join half1562 half1564)) (P199PureRanges.join half1566 (P199PureRanges.join half1568 half1570))) (P199PureRanges.join (P199PureRanges.join half1572 (P199PureRanges.join half1574 half1576)) (P199PureRanges.join half1578 (P199PureRanges.join half1580 half1582)))))
end P199.FiniteCarry.Pure
