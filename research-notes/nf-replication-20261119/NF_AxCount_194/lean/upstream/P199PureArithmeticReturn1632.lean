module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1632 : checkRange 1632 4 = true := rfl
private theorem half1632 : P199PureRanges.Between (fun i => check i = true) 1632 1636 := fun _ hl hu => checked_in_range verified1632 hl hu
private theorem verified1636 : checkRange 1636 4 = true := rfl
private theorem half1636 : P199PureRanges.Between (fun i => check i = true) 1636 1640 := fun _ hl hu => checked_in_range verified1636 hl hu
private theorem verified1640 : checkRange 1640 4 = true := rfl
private theorem half1640 : P199PureRanges.Between (fun i => check i = true) 1640 1644 := fun _ hl hu => checked_in_range verified1640 hl hu
private theorem verified1644 : checkRange 1644 4 = true := rfl
private theorem half1644 : P199PureRanges.Between (fun i => check i = true) 1644 1648 := fun _ hl hu => checked_in_range verified1644 hl hu
private theorem verified1648 : checkRange 1648 4 = true := rfl
private theorem half1648 : P199PureRanges.Between (fun i => check i = true) 1648 1652 := fun _ hl hu => checked_in_range verified1648 hl hu
private theorem verified1652 : checkRange 1652 4 = true := rfl
private theorem half1652 : P199PureRanges.Between (fun i => check i = true) 1652 1656 := fun _ hl hu => checked_in_range verified1652 hl hu
private theorem verified1656 : checkRange 1656 4 = true := rfl
private theorem half1656 : P199PureRanges.Between (fun i => check i = true) 1656 1660 := fun _ hl hu => checked_in_range verified1656 hl hu
private theorem verified1660 : checkRange 1660 4 = true := rfl
private theorem half1660 : P199PureRanges.Between (fun i => check i = true) 1660 1664 := fun _ hl hu => checked_in_range verified1660 hl hu
private theorem verified1664 : checkRange 1664 4 = true := rfl
private theorem half1664 : P199PureRanges.Between (fun i => check i = true) 1664 1668 := fun _ hl hu => checked_in_range verified1664 hl hu
private theorem verified1668 : checkRange 1668 4 = true := rfl
private theorem half1668 : P199PureRanges.Between (fun i => check i = true) 1668 1672 := fun _ hl hu => checked_in_range verified1668 hl hu
private theorem verified1672 : checkRange 1672 4 = true := rfl
private theorem half1672 : P199PureRanges.Between (fun i => check i = true) 1672 1676 := fun _ hl hu => checked_in_range verified1672 hl hu
private theorem verified1676 : checkRange 1676 4 = true := rfl
private theorem half1676 : P199PureRanges.Between (fun i => check i = true) 1676 1680 := fun _ hl hu => checked_in_range verified1676 hl hu
theorem block1632 : P199PureRanges.Between (fun i => check i = true) 1632 1680 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1632 (P199PureRanges.join half1636 half1640)) (P199PureRanges.join half1644 (P199PureRanges.join half1648 half1652))) (P199PureRanges.join (P199PureRanges.join half1656 (P199PureRanges.join half1660 half1664)) (P199PureRanges.join half1668 (P199PureRanges.join half1672 half1676))))
end P199.ArithmeticReturn.Pure
