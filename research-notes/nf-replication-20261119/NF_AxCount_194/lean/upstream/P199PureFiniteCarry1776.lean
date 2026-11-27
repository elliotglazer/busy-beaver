module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1776 : checkRange 1776 2 = true := rfl
private theorem half1776 : P199PureRanges.Between (fun i => check i = true) 1776 1778 := fun _ hl hu => checked_in_range verified1776 hl hu
private theorem verified1778 : checkRange 1778 2 = true := rfl
private theorem half1778 : P199PureRanges.Between (fun i => check i = true) 1778 1780 := fun _ hl hu => checked_in_range verified1778 hl hu
private theorem verified1780 : checkRange 1780 2 = true := rfl
private theorem half1780 : P199PureRanges.Between (fun i => check i = true) 1780 1782 := fun _ hl hu => checked_in_range verified1780 hl hu
private theorem verified1782 : checkRange 1782 2 = true := rfl
private theorem half1782 : P199PureRanges.Between (fun i => check i = true) 1782 1784 := fun _ hl hu => checked_in_range verified1782 hl hu
private theorem verified1784 : checkRange 1784 2 = true := rfl
private theorem half1784 : P199PureRanges.Between (fun i => check i = true) 1784 1786 := fun _ hl hu => checked_in_range verified1784 hl hu
private theorem verified1786 : checkRange 1786 2 = true := rfl
private theorem half1786 : P199PureRanges.Between (fun i => check i = true) 1786 1788 := fun _ hl hu => checked_in_range verified1786 hl hu
private theorem verified1788 : checkRange 1788 2 = true := rfl
private theorem half1788 : P199PureRanges.Between (fun i => check i = true) 1788 1790 := fun _ hl hu => checked_in_range verified1788 hl hu
private theorem verified1790 : checkRange 1790 2 = true := rfl
private theorem half1790 : P199PureRanges.Between (fun i => check i = true) 1790 1792 := fun _ hl hu => checked_in_range verified1790 hl hu
private theorem verified1792 : checkRange 1792 2 = true := rfl
private theorem half1792 : P199PureRanges.Between (fun i => check i = true) 1792 1794 := fun _ hl hu => checked_in_range verified1792 hl hu
private theorem verified1794 : checkRange 1794 2 = true := rfl
private theorem half1794 : P199PureRanges.Between (fun i => check i = true) 1794 1796 := fun _ hl hu => checked_in_range verified1794 hl hu
private theorem verified1796 : checkRange 1796 2 = true := rfl
private theorem half1796 : P199PureRanges.Between (fun i => check i = true) 1796 1798 := fun _ hl hu => checked_in_range verified1796 hl hu
private theorem verified1798 : checkRange 1798 2 = true := rfl
private theorem half1798 : P199PureRanges.Between (fun i => check i = true) 1798 1800 := fun _ hl hu => checked_in_range verified1798 hl hu
private theorem verified1800 : checkRange 1800 2 = true := rfl
private theorem half1800 : P199PureRanges.Between (fun i => check i = true) 1800 1802 := fun _ hl hu => checked_in_range verified1800 hl hu
private theorem verified1802 : checkRange 1802 2 = true := rfl
private theorem half1802 : P199PureRanges.Between (fun i => check i = true) 1802 1804 := fun _ hl hu => checked_in_range verified1802 hl hu
private theorem verified1804 : checkRange 1804 2 = true := rfl
private theorem half1804 : P199PureRanges.Between (fun i => check i = true) 1804 1806 := fun _ hl hu => checked_in_range verified1804 hl hu
private theorem verified1806 : checkRange 1806 2 = true := rfl
private theorem half1806 : P199PureRanges.Between (fun i => check i = true) 1806 1808 := fun _ hl hu => checked_in_range verified1806 hl hu
private theorem verified1808 : checkRange 1808 2 = true := rfl
private theorem half1808 : P199PureRanges.Between (fun i => check i = true) 1808 1810 := fun _ hl hu => checked_in_range verified1808 hl hu
private theorem verified1810 : checkRange 1810 2 = true := rfl
private theorem half1810 : P199PureRanges.Between (fun i => check i = true) 1810 1812 := fun _ hl hu => checked_in_range verified1810 hl hu
private theorem verified1812 : checkRange 1812 2 = true := rfl
private theorem half1812 : P199PureRanges.Between (fun i => check i = true) 1812 1814 := fun _ hl hu => checked_in_range verified1812 hl hu
private theorem verified1814 : checkRange 1814 2 = true := rfl
private theorem half1814 : P199PureRanges.Between (fun i => check i = true) 1814 1816 := fun _ hl hu => checked_in_range verified1814 hl hu
private theorem verified1816 : checkRange 1816 2 = true := rfl
private theorem half1816 : P199PureRanges.Between (fun i => check i = true) 1816 1818 := fun _ hl hu => checked_in_range verified1816 hl hu
private theorem verified1818 : checkRange 1818 2 = true := rfl
private theorem half1818 : P199PureRanges.Between (fun i => check i = true) 1818 1820 := fun _ hl hu => checked_in_range verified1818 hl hu
private theorem verified1820 : checkRange 1820 2 = true := rfl
private theorem half1820 : P199PureRanges.Between (fun i => check i = true) 1820 1822 := fun _ hl hu => checked_in_range verified1820 hl hu
private theorem verified1822 : checkRange 1822 2 = true := rfl
private theorem half1822 : P199PureRanges.Between (fun i => check i = true) 1822 1824 := fun _ hl hu => checked_in_range verified1822 hl hu
theorem block1776 : P199PureRanges.Between (fun i => check i = true) 1776 1824 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1776 (P199PureRanges.join half1778 half1780)) (P199PureRanges.join half1782 (P199PureRanges.join half1784 half1786))) (P199PureRanges.join (P199PureRanges.join half1788 (P199PureRanges.join half1790 half1792)) (P199PureRanges.join half1794 (P199PureRanges.join half1796 half1798)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1800 (P199PureRanges.join half1802 half1804)) (P199PureRanges.join half1806 (P199PureRanges.join half1808 half1810))) (P199PureRanges.join (P199PureRanges.join half1812 (P199PureRanges.join half1814 half1816)) (P199PureRanges.join half1818 (P199PureRanges.join half1820 half1822)))))
end P199.FiniteCarry.Pure
