module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1824 : checkRange 1824 4 = true := rfl
private theorem half1824 : P200PureRanges.Between (fun i => check i = true) 1824 1828 := fun _ hl hu => checked_in_range verified1824 hl hu
private theorem verified1828 : checkRange 1828 4 = true := rfl
private theorem half1828 : P200PureRanges.Between (fun i => check i = true) 1828 1832 := fun _ hl hu => checked_in_range verified1828 hl hu
private theorem verified1832 : checkRange 1832 4 = true := rfl
private theorem half1832 : P200PureRanges.Between (fun i => check i = true) 1832 1836 := fun _ hl hu => checked_in_range verified1832 hl hu
private theorem verified1836 : checkRange 1836 4 = true := rfl
private theorem half1836 : P200PureRanges.Between (fun i => check i = true) 1836 1840 := fun _ hl hu => checked_in_range verified1836 hl hu
private theorem verified1840 : checkRange 1840 4 = true := rfl
private theorem half1840 : P200PureRanges.Between (fun i => check i = true) 1840 1844 := fun _ hl hu => checked_in_range verified1840 hl hu
private theorem verified1844 : checkRange 1844 4 = true := rfl
private theorem half1844 : P200PureRanges.Between (fun i => check i = true) 1844 1848 := fun _ hl hu => checked_in_range verified1844 hl hu
private theorem verified1848 : checkRange 1848 4 = true := rfl
private theorem half1848 : P200PureRanges.Between (fun i => check i = true) 1848 1852 := fun _ hl hu => checked_in_range verified1848 hl hu
private theorem verified1852 : checkRange 1852 4 = true := rfl
private theorem half1852 : P200PureRanges.Between (fun i => check i = true) 1852 1856 := fun _ hl hu => checked_in_range verified1852 hl hu
private theorem verified1856 : checkRange 1856 4 = true := rfl
private theorem half1856 : P200PureRanges.Between (fun i => check i = true) 1856 1860 := fun _ hl hu => checked_in_range verified1856 hl hu
private theorem verified1860 : checkRange 1860 4 = true := rfl
private theorem half1860 : P200PureRanges.Between (fun i => check i = true) 1860 1864 := fun _ hl hu => checked_in_range verified1860 hl hu
private theorem verified1864 : checkRange 1864 4 = true := rfl
private theorem half1864 : P200PureRanges.Between (fun i => check i = true) 1864 1868 := fun _ hl hu => checked_in_range verified1864 hl hu
private theorem verified1868 : checkRange 1868 4 = true := rfl
private theorem half1868 : P200PureRanges.Between (fun i => check i = true) 1868 1872 := fun _ hl hu => checked_in_range verified1868 hl hu
theorem block1824 : P200PureRanges.Between (fun i => check i = true) 1824 1872 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1824 (P200PureRanges.join half1828 half1832)) (P200PureRanges.join half1836 (P200PureRanges.join half1840 half1844))) (P200PureRanges.join (P200PureRanges.join half1848 (P200PureRanges.join half1852 half1856)) (P200PureRanges.join half1860 (P200PureRanges.join half1864 half1868))))
end P200.ArithmeticReturn.Pure
