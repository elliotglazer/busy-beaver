module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1728 : checkRange 1728 2 = true := rfl
private theorem half1728 : P199PureRanges.Between (fun i => check i = true) 1728 1730 := fun _ hl hu => checked_in_range verified1728 hl hu
private theorem verified1730 : checkRange 1730 2 = true := rfl
private theorem half1730 : P199PureRanges.Between (fun i => check i = true) 1730 1732 := fun _ hl hu => checked_in_range verified1730 hl hu
private theorem verified1732 : checkRange 1732 2 = true := rfl
private theorem half1732 : P199PureRanges.Between (fun i => check i = true) 1732 1734 := fun _ hl hu => checked_in_range verified1732 hl hu
private theorem verified1734 : checkRange 1734 2 = true := rfl
private theorem half1734 : P199PureRanges.Between (fun i => check i = true) 1734 1736 := fun _ hl hu => checked_in_range verified1734 hl hu
private theorem verified1736 : checkRange 1736 2 = true := rfl
private theorem half1736 : P199PureRanges.Between (fun i => check i = true) 1736 1738 := fun _ hl hu => checked_in_range verified1736 hl hu
private theorem verified1738 : checkRange 1738 2 = true := rfl
private theorem half1738 : P199PureRanges.Between (fun i => check i = true) 1738 1740 := fun _ hl hu => checked_in_range verified1738 hl hu
private theorem verified1740 : checkRange 1740 2 = true := rfl
private theorem half1740 : P199PureRanges.Between (fun i => check i = true) 1740 1742 := fun _ hl hu => checked_in_range verified1740 hl hu
private theorem verified1742 : checkRange 1742 2 = true := rfl
private theorem half1742 : P199PureRanges.Between (fun i => check i = true) 1742 1744 := fun _ hl hu => checked_in_range verified1742 hl hu
private theorem verified1744 : checkRange 1744 2 = true := rfl
private theorem half1744 : P199PureRanges.Between (fun i => check i = true) 1744 1746 := fun _ hl hu => checked_in_range verified1744 hl hu
private theorem verified1746 : checkRange 1746 2 = true := rfl
private theorem half1746 : P199PureRanges.Between (fun i => check i = true) 1746 1748 := fun _ hl hu => checked_in_range verified1746 hl hu
private theorem verified1748 : checkRange 1748 2 = true := rfl
private theorem half1748 : P199PureRanges.Between (fun i => check i = true) 1748 1750 := fun _ hl hu => checked_in_range verified1748 hl hu
private theorem verified1750 : checkRange 1750 2 = true := rfl
private theorem half1750 : P199PureRanges.Between (fun i => check i = true) 1750 1752 := fun _ hl hu => checked_in_range verified1750 hl hu
private theorem verified1752 : checkRange 1752 2 = true := rfl
private theorem half1752 : P199PureRanges.Between (fun i => check i = true) 1752 1754 := fun _ hl hu => checked_in_range verified1752 hl hu
private theorem verified1754 : checkRange 1754 2 = true := rfl
private theorem half1754 : P199PureRanges.Between (fun i => check i = true) 1754 1756 := fun _ hl hu => checked_in_range verified1754 hl hu
private theorem verified1756 : checkRange 1756 2 = true := rfl
private theorem half1756 : P199PureRanges.Between (fun i => check i = true) 1756 1758 := fun _ hl hu => checked_in_range verified1756 hl hu
private theorem verified1758 : checkRange 1758 2 = true := rfl
private theorem half1758 : P199PureRanges.Between (fun i => check i = true) 1758 1760 := fun _ hl hu => checked_in_range verified1758 hl hu
private theorem verified1760 : checkRange 1760 2 = true := rfl
private theorem half1760 : P199PureRanges.Between (fun i => check i = true) 1760 1762 := fun _ hl hu => checked_in_range verified1760 hl hu
private theorem verified1762 : checkRange 1762 2 = true := rfl
private theorem half1762 : P199PureRanges.Between (fun i => check i = true) 1762 1764 := fun _ hl hu => checked_in_range verified1762 hl hu
private theorem verified1764 : checkRange 1764 2 = true := rfl
private theorem half1764 : P199PureRanges.Between (fun i => check i = true) 1764 1766 := fun _ hl hu => checked_in_range verified1764 hl hu
private theorem verified1766 : checkRange 1766 2 = true := rfl
private theorem half1766 : P199PureRanges.Between (fun i => check i = true) 1766 1768 := fun _ hl hu => checked_in_range verified1766 hl hu
private theorem verified1768 : checkRange 1768 2 = true := rfl
private theorem half1768 : P199PureRanges.Between (fun i => check i = true) 1768 1770 := fun _ hl hu => checked_in_range verified1768 hl hu
private theorem verified1770 : checkRange 1770 2 = true := rfl
private theorem half1770 : P199PureRanges.Between (fun i => check i = true) 1770 1772 := fun _ hl hu => checked_in_range verified1770 hl hu
private theorem verified1772 : checkRange 1772 2 = true := rfl
private theorem half1772 : P199PureRanges.Between (fun i => check i = true) 1772 1774 := fun _ hl hu => checked_in_range verified1772 hl hu
private theorem verified1774 : checkRange 1774 2 = true := rfl
private theorem half1774 : P199PureRanges.Between (fun i => check i = true) 1774 1776 := fun _ hl hu => checked_in_range verified1774 hl hu
theorem block1728 : P199PureRanges.Between (fun i => check i = true) 1728 1776 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1728 (P199PureRanges.join half1730 half1732)) (P199PureRanges.join half1734 (P199PureRanges.join half1736 half1738))) (P199PureRanges.join (P199PureRanges.join half1740 (P199PureRanges.join half1742 half1744)) (P199PureRanges.join half1746 (P199PureRanges.join half1748 half1750)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1752 (P199PureRanges.join half1754 half1756)) (P199PureRanges.join half1758 (P199PureRanges.join half1760 half1762))) (P199PureRanges.join (P199PureRanges.join half1764 (P199PureRanges.join half1766 half1768)) (P199PureRanges.join half1770 (P199PureRanges.join half1772 half1774)))))
end P199.FiniteCarry.Pure
