module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1824 : checkRange 1824 2 = true := rfl
private theorem half1824 : P199PureRanges.Between (fun i => check i = true) 1824 1826 := fun _ hl hu => checked_in_range verified1824 hl hu
private theorem verified1826 : checkRange 1826 2 = true := rfl
private theorem half1826 : P199PureRanges.Between (fun i => check i = true) 1826 1828 := fun _ hl hu => checked_in_range verified1826 hl hu
private theorem verified1828 : checkRange 1828 2 = true := rfl
private theorem half1828 : P199PureRanges.Between (fun i => check i = true) 1828 1830 := fun _ hl hu => checked_in_range verified1828 hl hu
private theorem verified1830 : checkRange 1830 2 = true := rfl
private theorem half1830 : P199PureRanges.Between (fun i => check i = true) 1830 1832 := fun _ hl hu => checked_in_range verified1830 hl hu
private theorem verified1832 : checkRange 1832 2 = true := rfl
private theorem half1832 : P199PureRanges.Between (fun i => check i = true) 1832 1834 := fun _ hl hu => checked_in_range verified1832 hl hu
private theorem verified1834 : checkRange 1834 2 = true := rfl
private theorem half1834 : P199PureRanges.Between (fun i => check i = true) 1834 1836 := fun _ hl hu => checked_in_range verified1834 hl hu
private theorem verified1836 : checkRange 1836 2 = true := rfl
private theorem half1836 : P199PureRanges.Between (fun i => check i = true) 1836 1838 := fun _ hl hu => checked_in_range verified1836 hl hu
private theorem verified1838 : checkRange 1838 2 = true := rfl
private theorem half1838 : P199PureRanges.Between (fun i => check i = true) 1838 1840 := fun _ hl hu => checked_in_range verified1838 hl hu
private theorem verified1840 : checkRange 1840 2 = true := rfl
private theorem half1840 : P199PureRanges.Between (fun i => check i = true) 1840 1842 := fun _ hl hu => checked_in_range verified1840 hl hu
private theorem verified1842 : checkRange 1842 2 = true := rfl
private theorem half1842 : P199PureRanges.Between (fun i => check i = true) 1842 1844 := fun _ hl hu => checked_in_range verified1842 hl hu
private theorem verified1844 : checkRange 1844 2 = true := rfl
private theorem half1844 : P199PureRanges.Between (fun i => check i = true) 1844 1846 := fun _ hl hu => checked_in_range verified1844 hl hu
private theorem verified1846 : checkRange 1846 2 = true := rfl
private theorem half1846 : P199PureRanges.Between (fun i => check i = true) 1846 1848 := fun _ hl hu => checked_in_range verified1846 hl hu
private theorem verified1848 : checkRange 1848 2 = true := rfl
private theorem half1848 : P199PureRanges.Between (fun i => check i = true) 1848 1850 := fun _ hl hu => checked_in_range verified1848 hl hu
private theorem verified1850 : checkRange 1850 2 = true := rfl
private theorem half1850 : P199PureRanges.Between (fun i => check i = true) 1850 1852 := fun _ hl hu => checked_in_range verified1850 hl hu
private theorem verified1852 : checkRange 1852 2 = true := rfl
private theorem half1852 : P199PureRanges.Between (fun i => check i = true) 1852 1854 := fun _ hl hu => checked_in_range verified1852 hl hu
private theorem verified1854 : checkRange 1854 2 = true := rfl
private theorem half1854 : P199PureRanges.Between (fun i => check i = true) 1854 1856 := fun _ hl hu => checked_in_range verified1854 hl hu
private theorem verified1856 : checkRange 1856 2 = true := rfl
private theorem half1856 : P199PureRanges.Between (fun i => check i = true) 1856 1858 := fun _ hl hu => checked_in_range verified1856 hl hu
private theorem verified1858 : checkRange 1858 2 = true := rfl
private theorem half1858 : P199PureRanges.Between (fun i => check i = true) 1858 1860 := fun _ hl hu => checked_in_range verified1858 hl hu
private theorem verified1860 : checkRange 1860 2 = true := rfl
private theorem half1860 : P199PureRanges.Between (fun i => check i = true) 1860 1862 := fun _ hl hu => checked_in_range verified1860 hl hu
private theorem verified1862 : checkRange 1862 2 = true := rfl
private theorem half1862 : P199PureRanges.Between (fun i => check i = true) 1862 1864 := fun _ hl hu => checked_in_range verified1862 hl hu
private theorem verified1864 : checkRange 1864 2 = true := rfl
private theorem half1864 : P199PureRanges.Between (fun i => check i = true) 1864 1866 := fun _ hl hu => checked_in_range verified1864 hl hu
private theorem verified1866 : checkRange 1866 2 = true := rfl
private theorem half1866 : P199PureRanges.Between (fun i => check i = true) 1866 1868 := fun _ hl hu => checked_in_range verified1866 hl hu
private theorem verified1868 : checkRange 1868 2 = true := rfl
private theorem half1868 : P199PureRanges.Between (fun i => check i = true) 1868 1870 := fun _ hl hu => checked_in_range verified1868 hl hu
private theorem verified1870 : checkRange 1870 2 = true := rfl
private theorem half1870 : P199PureRanges.Between (fun i => check i = true) 1870 1872 := fun _ hl hu => checked_in_range verified1870 hl hu
theorem block1824 : P199PureRanges.Between (fun i => check i = true) 1824 1872 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1824 (P199PureRanges.join half1826 half1828)) (P199PureRanges.join half1830 (P199PureRanges.join half1832 half1834))) (P199PureRanges.join (P199PureRanges.join half1836 (P199PureRanges.join half1838 half1840)) (P199PureRanges.join half1842 (P199PureRanges.join half1844 half1846)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1848 (P199PureRanges.join half1850 half1852)) (P199PureRanges.join half1854 (P199PureRanges.join half1856 half1858))) (P199PureRanges.join (P199PureRanges.join half1860 (P199PureRanges.join half1862 half1864)) (P199PureRanges.join half1866 (P199PureRanges.join half1868 half1870)))))
end P199.FiniteCarry.Pure
