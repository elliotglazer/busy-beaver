module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1584 : checkRange 1584 2 = true := rfl
private theorem half1584 : P199PureRanges.Between (fun i => check i = true) 1584 1586 := fun _ hl hu => checked_in_range verified1584 hl hu
private theorem verified1586 : checkRange 1586 2 = true := rfl
private theorem half1586 : P199PureRanges.Between (fun i => check i = true) 1586 1588 := fun _ hl hu => checked_in_range verified1586 hl hu
private theorem verified1588 : checkRange 1588 2 = true := rfl
private theorem half1588 : P199PureRanges.Between (fun i => check i = true) 1588 1590 := fun _ hl hu => checked_in_range verified1588 hl hu
private theorem verified1590 : checkRange 1590 2 = true := rfl
private theorem half1590 : P199PureRanges.Between (fun i => check i = true) 1590 1592 := fun _ hl hu => checked_in_range verified1590 hl hu
private theorem verified1592 : checkRange 1592 2 = true := rfl
private theorem half1592 : P199PureRanges.Between (fun i => check i = true) 1592 1594 := fun _ hl hu => checked_in_range verified1592 hl hu
private theorem verified1594 : checkRange 1594 2 = true := rfl
private theorem half1594 : P199PureRanges.Between (fun i => check i = true) 1594 1596 := fun _ hl hu => checked_in_range verified1594 hl hu
private theorem verified1596 : checkRange 1596 2 = true := rfl
private theorem half1596 : P199PureRanges.Between (fun i => check i = true) 1596 1598 := fun _ hl hu => checked_in_range verified1596 hl hu
private theorem verified1598 : checkRange 1598 2 = true := rfl
private theorem half1598 : P199PureRanges.Between (fun i => check i = true) 1598 1600 := fun _ hl hu => checked_in_range verified1598 hl hu
private theorem verified1600 : checkRange 1600 2 = true := rfl
private theorem half1600 : P199PureRanges.Between (fun i => check i = true) 1600 1602 := fun _ hl hu => checked_in_range verified1600 hl hu
private theorem verified1602 : checkRange 1602 2 = true := rfl
private theorem half1602 : P199PureRanges.Between (fun i => check i = true) 1602 1604 := fun _ hl hu => checked_in_range verified1602 hl hu
private theorem verified1604 : checkRange 1604 2 = true := rfl
private theorem half1604 : P199PureRanges.Between (fun i => check i = true) 1604 1606 := fun _ hl hu => checked_in_range verified1604 hl hu
private theorem verified1606 : checkRange 1606 2 = true := rfl
private theorem half1606 : P199PureRanges.Between (fun i => check i = true) 1606 1608 := fun _ hl hu => checked_in_range verified1606 hl hu
private theorem verified1608 : checkRange 1608 2 = true := rfl
private theorem half1608 : P199PureRanges.Between (fun i => check i = true) 1608 1610 := fun _ hl hu => checked_in_range verified1608 hl hu
private theorem verified1610 : checkRange 1610 2 = true := rfl
private theorem half1610 : P199PureRanges.Between (fun i => check i = true) 1610 1612 := fun _ hl hu => checked_in_range verified1610 hl hu
private theorem verified1612 : checkRange 1612 2 = true := rfl
private theorem half1612 : P199PureRanges.Between (fun i => check i = true) 1612 1614 := fun _ hl hu => checked_in_range verified1612 hl hu
private theorem verified1614 : checkRange 1614 2 = true := rfl
private theorem half1614 : P199PureRanges.Between (fun i => check i = true) 1614 1616 := fun _ hl hu => checked_in_range verified1614 hl hu
private theorem verified1616 : checkRange 1616 2 = true := rfl
private theorem half1616 : P199PureRanges.Between (fun i => check i = true) 1616 1618 := fun _ hl hu => checked_in_range verified1616 hl hu
private theorem verified1618 : checkRange 1618 2 = true := rfl
private theorem half1618 : P199PureRanges.Between (fun i => check i = true) 1618 1620 := fun _ hl hu => checked_in_range verified1618 hl hu
private theorem verified1620 : checkRange 1620 2 = true := rfl
private theorem half1620 : P199PureRanges.Between (fun i => check i = true) 1620 1622 := fun _ hl hu => checked_in_range verified1620 hl hu
private theorem verified1622 : checkRange 1622 2 = true := rfl
private theorem half1622 : P199PureRanges.Between (fun i => check i = true) 1622 1624 := fun _ hl hu => checked_in_range verified1622 hl hu
private theorem verified1624 : checkRange 1624 2 = true := rfl
private theorem half1624 : P199PureRanges.Between (fun i => check i = true) 1624 1626 := fun _ hl hu => checked_in_range verified1624 hl hu
private theorem verified1626 : checkRange 1626 2 = true := rfl
private theorem half1626 : P199PureRanges.Between (fun i => check i = true) 1626 1628 := fun _ hl hu => checked_in_range verified1626 hl hu
private theorem verified1628 : checkRange 1628 2 = true := rfl
private theorem half1628 : P199PureRanges.Between (fun i => check i = true) 1628 1630 := fun _ hl hu => checked_in_range verified1628 hl hu
private theorem verified1630 : checkRange 1630 2 = true := rfl
private theorem half1630 : P199PureRanges.Between (fun i => check i = true) 1630 1632 := fun _ hl hu => checked_in_range verified1630 hl hu
theorem block1584 : P199PureRanges.Between (fun i => check i = true) 1584 1632 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1584 (P199PureRanges.join half1586 half1588)) (P199PureRanges.join half1590 (P199PureRanges.join half1592 half1594))) (P199PureRanges.join (P199PureRanges.join half1596 (P199PureRanges.join half1598 half1600)) (P199PureRanges.join half1602 (P199PureRanges.join half1604 half1606)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1608 (P199PureRanges.join half1610 half1612)) (P199PureRanges.join half1614 (P199PureRanges.join half1616 half1618))) (P199PureRanges.join (P199PureRanges.join half1620 (P199PureRanges.join half1622 half1624)) (P199PureRanges.join half1626 (P199PureRanges.join half1628 half1630)))))
end P199.FiniteCarry.Pure
