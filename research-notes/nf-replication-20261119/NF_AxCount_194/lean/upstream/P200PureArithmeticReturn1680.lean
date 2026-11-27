module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1680 : checkRange 1680 4 = true := rfl
private theorem half1680 : P200PureRanges.Between (fun i => check i = true) 1680 1684 := fun _ hl hu => checked_in_range verified1680 hl hu
private theorem verified1684 : checkRange 1684 4 = true := rfl
private theorem half1684 : P200PureRanges.Between (fun i => check i = true) 1684 1688 := fun _ hl hu => checked_in_range verified1684 hl hu
private theorem verified1688 : checkRange 1688 4 = true := rfl
private theorem half1688 : P200PureRanges.Between (fun i => check i = true) 1688 1692 := fun _ hl hu => checked_in_range verified1688 hl hu
private theorem verified1692 : checkRange 1692 4 = true := rfl
private theorem half1692 : P200PureRanges.Between (fun i => check i = true) 1692 1696 := fun _ hl hu => checked_in_range verified1692 hl hu
private theorem verified1696 : checkRange 1696 4 = true := rfl
private theorem half1696 : P200PureRanges.Between (fun i => check i = true) 1696 1700 := fun _ hl hu => checked_in_range verified1696 hl hu
private theorem verified1700 : checkRange 1700 4 = true := rfl
private theorem half1700 : P200PureRanges.Between (fun i => check i = true) 1700 1704 := fun _ hl hu => checked_in_range verified1700 hl hu
private theorem verified1704 : checkRange 1704 4 = true := rfl
private theorem half1704 : P200PureRanges.Between (fun i => check i = true) 1704 1708 := fun _ hl hu => checked_in_range verified1704 hl hu
private theorem verified1708 : checkRange 1708 4 = true := rfl
private theorem half1708 : P200PureRanges.Between (fun i => check i = true) 1708 1712 := fun _ hl hu => checked_in_range verified1708 hl hu
private theorem verified1712 : checkRange 1712 4 = true := rfl
private theorem half1712 : P200PureRanges.Between (fun i => check i = true) 1712 1716 := fun _ hl hu => checked_in_range verified1712 hl hu
private theorem verified1716 : checkRange 1716 4 = true := rfl
private theorem half1716 : P200PureRanges.Between (fun i => check i = true) 1716 1720 := fun _ hl hu => checked_in_range verified1716 hl hu
private theorem verified1720 : checkRange 1720 4 = true := rfl
private theorem half1720 : P200PureRanges.Between (fun i => check i = true) 1720 1724 := fun _ hl hu => checked_in_range verified1720 hl hu
private theorem verified1724 : checkRange 1724 4 = true := rfl
private theorem half1724 : P200PureRanges.Between (fun i => check i = true) 1724 1728 := fun _ hl hu => checked_in_range verified1724 hl hu
theorem block1680 : P200PureRanges.Between (fun i => check i = true) 1680 1728 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1680 (P200PureRanges.join half1684 half1688)) (P200PureRanges.join half1692 (P200PureRanges.join half1696 half1700))) (P200PureRanges.join (P200PureRanges.join half1704 (P200PureRanges.join half1708 half1712)) (P200PureRanges.join half1716 (P200PureRanges.join half1720 half1724))))
end P200.ArithmeticReturn.Pure
