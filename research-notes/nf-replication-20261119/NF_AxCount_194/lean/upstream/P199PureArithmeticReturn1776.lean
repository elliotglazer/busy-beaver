module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1776 : checkRange 1776 4 = true := rfl
private theorem half1776 : P199PureRanges.Between (fun i => check i = true) 1776 1780 := fun _ hl hu => checked_in_range verified1776 hl hu
private theorem verified1780 : checkRange 1780 4 = true := rfl
private theorem half1780 : P199PureRanges.Between (fun i => check i = true) 1780 1784 := fun _ hl hu => checked_in_range verified1780 hl hu
private theorem verified1784 : checkRange 1784 4 = true := rfl
private theorem half1784 : P199PureRanges.Between (fun i => check i = true) 1784 1788 := fun _ hl hu => checked_in_range verified1784 hl hu
private theorem verified1788 : checkRange 1788 4 = true := rfl
private theorem half1788 : P199PureRanges.Between (fun i => check i = true) 1788 1792 := fun _ hl hu => checked_in_range verified1788 hl hu
private theorem verified1792 : checkRange 1792 4 = true := rfl
private theorem half1792 : P199PureRanges.Between (fun i => check i = true) 1792 1796 := fun _ hl hu => checked_in_range verified1792 hl hu
private theorem verified1796 : checkRange 1796 4 = true := rfl
private theorem half1796 : P199PureRanges.Between (fun i => check i = true) 1796 1800 := fun _ hl hu => checked_in_range verified1796 hl hu
private theorem verified1800 : checkRange 1800 4 = true := rfl
private theorem half1800 : P199PureRanges.Between (fun i => check i = true) 1800 1804 := fun _ hl hu => checked_in_range verified1800 hl hu
private theorem verified1804 : checkRange 1804 4 = true := rfl
private theorem half1804 : P199PureRanges.Between (fun i => check i = true) 1804 1808 := fun _ hl hu => checked_in_range verified1804 hl hu
private theorem verified1808 : checkRange 1808 4 = true := rfl
private theorem half1808 : P199PureRanges.Between (fun i => check i = true) 1808 1812 := fun _ hl hu => checked_in_range verified1808 hl hu
private theorem verified1812 : checkRange 1812 4 = true := rfl
private theorem half1812 : P199PureRanges.Between (fun i => check i = true) 1812 1816 := fun _ hl hu => checked_in_range verified1812 hl hu
private theorem verified1816 : checkRange 1816 4 = true := rfl
private theorem half1816 : P199PureRanges.Between (fun i => check i = true) 1816 1820 := fun _ hl hu => checked_in_range verified1816 hl hu
private theorem verified1820 : checkRange 1820 4 = true := rfl
private theorem half1820 : P199PureRanges.Between (fun i => check i = true) 1820 1824 := fun _ hl hu => checked_in_range verified1820 hl hu
theorem block1776 : P199PureRanges.Between (fun i => check i = true) 1776 1824 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1776 (P199PureRanges.join half1780 half1784)) (P199PureRanges.join half1788 (P199PureRanges.join half1792 half1796))) (P199PureRanges.join (P199PureRanges.join half1800 (P199PureRanges.join half1804 half1808)) (P199PureRanges.join half1812 (P199PureRanges.join half1816 half1820))))
end P199.ArithmeticReturn.Pure
