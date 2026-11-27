module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1632 : checkRange 1632 2 = true := rfl
private theorem half1632 : P199PureRanges.Between (fun i => check i = true) 1632 1634 := fun _ hl hu => checked_in_range verified1632 hl hu
private theorem verified1634 : checkRange 1634 2 = true := rfl
private theorem half1634 : P199PureRanges.Between (fun i => check i = true) 1634 1636 := fun _ hl hu => checked_in_range verified1634 hl hu
private theorem verified1636 : checkRange 1636 2 = true := rfl
private theorem half1636 : P199PureRanges.Between (fun i => check i = true) 1636 1638 := fun _ hl hu => checked_in_range verified1636 hl hu
private theorem verified1638 : checkRange 1638 2 = true := rfl
private theorem half1638 : P199PureRanges.Between (fun i => check i = true) 1638 1640 := fun _ hl hu => checked_in_range verified1638 hl hu
private theorem verified1640 : checkRange 1640 2 = true := rfl
private theorem half1640 : P199PureRanges.Between (fun i => check i = true) 1640 1642 := fun _ hl hu => checked_in_range verified1640 hl hu
private theorem verified1642 : checkRange 1642 2 = true := rfl
private theorem half1642 : P199PureRanges.Between (fun i => check i = true) 1642 1644 := fun _ hl hu => checked_in_range verified1642 hl hu
private theorem verified1644 : checkRange 1644 2 = true := rfl
private theorem half1644 : P199PureRanges.Between (fun i => check i = true) 1644 1646 := fun _ hl hu => checked_in_range verified1644 hl hu
private theorem verified1646 : checkRange 1646 2 = true := rfl
private theorem half1646 : P199PureRanges.Between (fun i => check i = true) 1646 1648 := fun _ hl hu => checked_in_range verified1646 hl hu
private theorem verified1648 : checkRange 1648 2 = true := rfl
private theorem half1648 : P199PureRanges.Between (fun i => check i = true) 1648 1650 := fun _ hl hu => checked_in_range verified1648 hl hu
private theorem verified1650 : checkRange 1650 2 = true := rfl
private theorem half1650 : P199PureRanges.Between (fun i => check i = true) 1650 1652 := fun _ hl hu => checked_in_range verified1650 hl hu
private theorem verified1652 : checkRange 1652 2 = true := rfl
private theorem half1652 : P199PureRanges.Between (fun i => check i = true) 1652 1654 := fun _ hl hu => checked_in_range verified1652 hl hu
private theorem verified1654 : checkRange 1654 2 = true := rfl
private theorem half1654 : P199PureRanges.Between (fun i => check i = true) 1654 1656 := fun _ hl hu => checked_in_range verified1654 hl hu
private theorem verified1656 : checkRange 1656 2 = true := rfl
private theorem half1656 : P199PureRanges.Between (fun i => check i = true) 1656 1658 := fun _ hl hu => checked_in_range verified1656 hl hu
private theorem verified1658 : checkRange 1658 2 = true := rfl
private theorem half1658 : P199PureRanges.Between (fun i => check i = true) 1658 1660 := fun _ hl hu => checked_in_range verified1658 hl hu
private theorem verified1660 : checkRange 1660 2 = true := rfl
private theorem half1660 : P199PureRanges.Between (fun i => check i = true) 1660 1662 := fun _ hl hu => checked_in_range verified1660 hl hu
private theorem verified1662 : checkRange 1662 2 = true := rfl
private theorem half1662 : P199PureRanges.Between (fun i => check i = true) 1662 1664 := fun _ hl hu => checked_in_range verified1662 hl hu
private theorem verified1664 : checkRange 1664 2 = true := rfl
private theorem half1664 : P199PureRanges.Between (fun i => check i = true) 1664 1666 := fun _ hl hu => checked_in_range verified1664 hl hu
private theorem verified1666 : checkRange 1666 2 = true := rfl
private theorem half1666 : P199PureRanges.Between (fun i => check i = true) 1666 1668 := fun _ hl hu => checked_in_range verified1666 hl hu
private theorem verified1668 : checkRange 1668 2 = true := rfl
private theorem half1668 : P199PureRanges.Between (fun i => check i = true) 1668 1670 := fun _ hl hu => checked_in_range verified1668 hl hu
private theorem verified1670 : checkRange 1670 2 = true := rfl
private theorem half1670 : P199PureRanges.Between (fun i => check i = true) 1670 1672 := fun _ hl hu => checked_in_range verified1670 hl hu
private theorem verified1672 : checkRange 1672 2 = true := rfl
private theorem half1672 : P199PureRanges.Between (fun i => check i = true) 1672 1674 := fun _ hl hu => checked_in_range verified1672 hl hu
private theorem verified1674 : checkRange 1674 2 = true := rfl
private theorem half1674 : P199PureRanges.Between (fun i => check i = true) 1674 1676 := fun _ hl hu => checked_in_range verified1674 hl hu
private theorem verified1676 : checkRange 1676 2 = true := rfl
private theorem half1676 : P199PureRanges.Between (fun i => check i = true) 1676 1678 := fun _ hl hu => checked_in_range verified1676 hl hu
private theorem verified1678 : checkRange 1678 2 = true := rfl
private theorem half1678 : P199PureRanges.Between (fun i => check i = true) 1678 1680 := fun _ hl hu => checked_in_range verified1678 hl hu
theorem block1632 : P199PureRanges.Between (fun i => check i = true) 1632 1680 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1632 (P199PureRanges.join half1634 half1636)) (P199PureRanges.join half1638 (P199PureRanges.join half1640 half1642))) (P199PureRanges.join (P199PureRanges.join half1644 (P199PureRanges.join half1646 half1648)) (P199PureRanges.join half1650 (P199PureRanges.join half1652 half1654)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1656 (P199PureRanges.join half1658 half1660)) (P199PureRanges.join half1662 (P199PureRanges.join half1664 half1666))) (P199PureRanges.join (P199PureRanges.join half1668 (P199PureRanges.join half1670 half1672)) (P199PureRanges.join half1674 (P199PureRanges.join half1676 half1678)))))
end P199.FiniteCarry.Pure
