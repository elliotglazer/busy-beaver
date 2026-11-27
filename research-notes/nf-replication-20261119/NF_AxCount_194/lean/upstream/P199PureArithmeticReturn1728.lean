module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1728 : checkRange 1728 4 = true := rfl
private theorem half1728 : P199PureRanges.Between (fun i => check i = true) 1728 1732 := fun _ hl hu => checked_in_range verified1728 hl hu
private theorem verified1732 : checkRange 1732 4 = true := rfl
private theorem half1732 : P199PureRanges.Between (fun i => check i = true) 1732 1736 := fun _ hl hu => checked_in_range verified1732 hl hu
private theorem verified1736 : checkRange 1736 4 = true := rfl
private theorem half1736 : P199PureRanges.Between (fun i => check i = true) 1736 1740 := fun _ hl hu => checked_in_range verified1736 hl hu
private theorem verified1740 : checkRange 1740 4 = true := rfl
private theorem half1740 : P199PureRanges.Between (fun i => check i = true) 1740 1744 := fun _ hl hu => checked_in_range verified1740 hl hu
private theorem verified1744 : checkRange 1744 4 = true := rfl
private theorem half1744 : P199PureRanges.Between (fun i => check i = true) 1744 1748 := fun _ hl hu => checked_in_range verified1744 hl hu
private theorem verified1748 : checkRange 1748 4 = true := rfl
private theorem half1748 : P199PureRanges.Between (fun i => check i = true) 1748 1752 := fun _ hl hu => checked_in_range verified1748 hl hu
private theorem verified1752 : checkRange 1752 4 = true := rfl
private theorem half1752 : P199PureRanges.Between (fun i => check i = true) 1752 1756 := fun _ hl hu => checked_in_range verified1752 hl hu
private theorem verified1756 : checkRange 1756 4 = true := rfl
private theorem half1756 : P199PureRanges.Between (fun i => check i = true) 1756 1760 := fun _ hl hu => checked_in_range verified1756 hl hu
private theorem verified1760 : checkRange 1760 4 = true := rfl
private theorem half1760 : P199PureRanges.Between (fun i => check i = true) 1760 1764 := fun _ hl hu => checked_in_range verified1760 hl hu
private theorem verified1764 : checkRange 1764 4 = true := rfl
private theorem half1764 : P199PureRanges.Between (fun i => check i = true) 1764 1768 := fun _ hl hu => checked_in_range verified1764 hl hu
private theorem verified1768 : checkRange 1768 4 = true := rfl
private theorem half1768 : P199PureRanges.Between (fun i => check i = true) 1768 1772 := fun _ hl hu => checked_in_range verified1768 hl hu
private theorem verified1772 : checkRange 1772 4 = true := rfl
private theorem half1772 : P199PureRanges.Between (fun i => check i = true) 1772 1776 := fun _ hl hu => checked_in_range verified1772 hl hu
theorem block1728 : P199PureRanges.Between (fun i => check i = true) 1728 1776 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1728 (P199PureRanges.join half1732 half1736)) (P199PureRanges.join half1740 (P199PureRanges.join half1744 half1748))) (P199PureRanges.join (P199PureRanges.join half1752 (P199PureRanges.join half1756 half1760)) (P199PureRanges.join half1764 (P199PureRanges.join half1768 half1772))))
end P199.ArithmeticReturn.Pure
