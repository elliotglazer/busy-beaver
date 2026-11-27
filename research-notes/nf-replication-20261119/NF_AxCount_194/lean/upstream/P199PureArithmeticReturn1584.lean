module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1584 : checkRange 1584 4 = true := rfl
private theorem half1584 : P199PureRanges.Between (fun i => check i = true) 1584 1588 := fun _ hl hu => checked_in_range verified1584 hl hu
private theorem verified1588 : checkRange 1588 4 = true := rfl
private theorem half1588 : P199PureRanges.Between (fun i => check i = true) 1588 1592 := fun _ hl hu => checked_in_range verified1588 hl hu
private theorem verified1592 : checkRange 1592 4 = true := rfl
private theorem half1592 : P199PureRanges.Between (fun i => check i = true) 1592 1596 := fun _ hl hu => checked_in_range verified1592 hl hu
private theorem verified1596 : checkRange 1596 4 = true := rfl
private theorem half1596 : P199PureRanges.Between (fun i => check i = true) 1596 1600 := fun _ hl hu => checked_in_range verified1596 hl hu
private theorem verified1600 : checkRange 1600 4 = true := rfl
private theorem half1600 : P199PureRanges.Between (fun i => check i = true) 1600 1604 := fun _ hl hu => checked_in_range verified1600 hl hu
private theorem verified1604 : checkRange 1604 4 = true := rfl
private theorem half1604 : P199PureRanges.Between (fun i => check i = true) 1604 1608 := fun _ hl hu => checked_in_range verified1604 hl hu
private theorem verified1608 : checkRange 1608 4 = true := rfl
private theorem half1608 : P199PureRanges.Between (fun i => check i = true) 1608 1612 := fun _ hl hu => checked_in_range verified1608 hl hu
private theorem verified1612 : checkRange 1612 4 = true := rfl
private theorem half1612 : P199PureRanges.Between (fun i => check i = true) 1612 1616 := fun _ hl hu => checked_in_range verified1612 hl hu
private theorem verified1616 : checkRange 1616 4 = true := rfl
private theorem half1616 : P199PureRanges.Between (fun i => check i = true) 1616 1620 := fun _ hl hu => checked_in_range verified1616 hl hu
private theorem verified1620 : checkRange 1620 4 = true := rfl
private theorem half1620 : P199PureRanges.Between (fun i => check i = true) 1620 1624 := fun _ hl hu => checked_in_range verified1620 hl hu
private theorem verified1624 : checkRange 1624 4 = true := rfl
private theorem half1624 : P199PureRanges.Between (fun i => check i = true) 1624 1628 := fun _ hl hu => checked_in_range verified1624 hl hu
private theorem verified1628 : checkRange 1628 4 = true := rfl
private theorem half1628 : P199PureRanges.Between (fun i => check i = true) 1628 1632 := fun _ hl hu => checked_in_range verified1628 hl hu
theorem block1584 : P199PureRanges.Between (fun i => check i = true) 1584 1632 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1584 (P199PureRanges.join half1588 half1592)) (P199PureRanges.join half1596 (P199PureRanges.join half1600 half1604))) (P199PureRanges.join (P199PureRanges.join half1608 (P199PureRanges.join half1612 half1616)) (P199PureRanges.join half1620 (P199PureRanges.join half1624 half1628))))
end P199.ArithmeticReturn.Pure
