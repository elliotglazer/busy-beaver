module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1680 : checkRange 1680 2 = true := rfl
private theorem half1680 : P199PureRanges.Between (fun i => check i = true) 1680 1682 := fun _ hl hu => checked_in_range verified1680 hl hu
private theorem verified1682 : checkRange 1682 2 = true := rfl
private theorem half1682 : P199PureRanges.Between (fun i => check i = true) 1682 1684 := fun _ hl hu => checked_in_range verified1682 hl hu
private theorem verified1684 : checkRange 1684 2 = true := rfl
private theorem half1684 : P199PureRanges.Between (fun i => check i = true) 1684 1686 := fun _ hl hu => checked_in_range verified1684 hl hu
private theorem verified1686 : checkRange 1686 2 = true := rfl
private theorem half1686 : P199PureRanges.Between (fun i => check i = true) 1686 1688 := fun _ hl hu => checked_in_range verified1686 hl hu
private theorem verified1688 : checkRange 1688 2 = true := rfl
private theorem half1688 : P199PureRanges.Between (fun i => check i = true) 1688 1690 := fun _ hl hu => checked_in_range verified1688 hl hu
private theorem verified1690 : checkRange 1690 2 = true := rfl
private theorem half1690 : P199PureRanges.Between (fun i => check i = true) 1690 1692 := fun _ hl hu => checked_in_range verified1690 hl hu
private theorem verified1692 : checkRange 1692 2 = true := rfl
private theorem half1692 : P199PureRanges.Between (fun i => check i = true) 1692 1694 := fun _ hl hu => checked_in_range verified1692 hl hu
private theorem verified1694 : checkRange 1694 2 = true := rfl
private theorem half1694 : P199PureRanges.Between (fun i => check i = true) 1694 1696 := fun _ hl hu => checked_in_range verified1694 hl hu
private theorem verified1696 : checkRange 1696 2 = true := rfl
private theorem half1696 : P199PureRanges.Between (fun i => check i = true) 1696 1698 := fun _ hl hu => checked_in_range verified1696 hl hu
private theorem verified1698 : checkRange 1698 2 = true := rfl
private theorem half1698 : P199PureRanges.Between (fun i => check i = true) 1698 1700 := fun _ hl hu => checked_in_range verified1698 hl hu
private theorem verified1700 : checkRange 1700 2 = true := rfl
private theorem half1700 : P199PureRanges.Between (fun i => check i = true) 1700 1702 := fun _ hl hu => checked_in_range verified1700 hl hu
private theorem verified1702 : checkRange 1702 2 = true := rfl
private theorem half1702 : P199PureRanges.Between (fun i => check i = true) 1702 1704 := fun _ hl hu => checked_in_range verified1702 hl hu
private theorem verified1704 : checkRange 1704 2 = true := rfl
private theorem half1704 : P199PureRanges.Between (fun i => check i = true) 1704 1706 := fun _ hl hu => checked_in_range verified1704 hl hu
private theorem verified1706 : checkRange 1706 2 = true := rfl
private theorem half1706 : P199PureRanges.Between (fun i => check i = true) 1706 1708 := fun _ hl hu => checked_in_range verified1706 hl hu
private theorem verified1708 : checkRange 1708 2 = true := rfl
private theorem half1708 : P199PureRanges.Between (fun i => check i = true) 1708 1710 := fun _ hl hu => checked_in_range verified1708 hl hu
private theorem verified1710 : checkRange 1710 2 = true := rfl
private theorem half1710 : P199PureRanges.Between (fun i => check i = true) 1710 1712 := fun _ hl hu => checked_in_range verified1710 hl hu
private theorem verified1712 : checkRange 1712 2 = true := rfl
private theorem half1712 : P199PureRanges.Between (fun i => check i = true) 1712 1714 := fun _ hl hu => checked_in_range verified1712 hl hu
private theorem verified1714 : checkRange 1714 2 = true := rfl
private theorem half1714 : P199PureRanges.Between (fun i => check i = true) 1714 1716 := fun _ hl hu => checked_in_range verified1714 hl hu
private theorem verified1716 : checkRange 1716 2 = true := rfl
private theorem half1716 : P199PureRanges.Between (fun i => check i = true) 1716 1718 := fun _ hl hu => checked_in_range verified1716 hl hu
private theorem verified1718 : checkRange 1718 2 = true := rfl
private theorem half1718 : P199PureRanges.Between (fun i => check i = true) 1718 1720 := fun _ hl hu => checked_in_range verified1718 hl hu
private theorem verified1720 : checkRange 1720 2 = true := rfl
private theorem half1720 : P199PureRanges.Between (fun i => check i = true) 1720 1722 := fun _ hl hu => checked_in_range verified1720 hl hu
private theorem verified1722 : checkRange 1722 2 = true := rfl
private theorem half1722 : P199PureRanges.Between (fun i => check i = true) 1722 1724 := fun _ hl hu => checked_in_range verified1722 hl hu
private theorem verified1724 : checkRange 1724 2 = true := rfl
private theorem half1724 : P199PureRanges.Between (fun i => check i = true) 1724 1726 := fun _ hl hu => checked_in_range verified1724 hl hu
private theorem verified1726 : checkRange 1726 2 = true := rfl
private theorem half1726 : P199PureRanges.Between (fun i => check i = true) 1726 1728 := fun _ hl hu => checked_in_range verified1726 hl hu
theorem block1680 : P199PureRanges.Between (fun i => check i = true) 1680 1728 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1680 (P199PureRanges.join half1682 half1684)) (P199PureRanges.join half1686 (P199PureRanges.join half1688 half1690))) (P199PureRanges.join (P199PureRanges.join half1692 (P199PureRanges.join half1694 half1696)) (P199PureRanges.join half1698 (P199PureRanges.join half1700 half1702)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1704 (P199PureRanges.join half1706 half1708)) (P199PureRanges.join half1710 (P199PureRanges.join half1712 half1714))) (P199PureRanges.join (P199PureRanges.join half1716 (P199PureRanges.join half1718 half1720)) (P199PureRanges.join half1722 (P199PureRanges.join half1724 half1726)))))
end P199.FiniteCarry.Pure
