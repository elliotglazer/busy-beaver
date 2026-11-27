module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1968 : checkRange 1968 4 = true := rfl
private theorem half1968 : P200PureRanges.Between (fun i => check i = true) 1968 1972 := fun _ hl hu => checked_in_range verified1968 hl hu
private theorem verified1972 : checkRange 1972 4 = true := rfl
private theorem half1972 : P200PureRanges.Between (fun i => check i = true) 1972 1976 := fun _ hl hu => checked_in_range verified1972 hl hu
private theorem verified1976 : checkRange 1976 4 = true := rfl
private theorem half1976 : P200PureRanges.Between (fun i => check i = true) 1976 1980 := fun _ hl hu => checked_in_range verified1976 hl hu
private theorem verified1980 : checkRange 1980 4 = true := rfl
private theorem half1980 : P200PureRanges.Between (fun i => check i = true) 1980 1984 := fun _ hl hu => checked_in_range verified1980 hl hu
private theorem verified1984 : checkRange 1984 4 = true := rfl
private theorem half1984 : P200PureRanges.Between (fun i => check i = true) 1984 1988 := fun _ hl hu => checked_in_range verified1984 hl hu
private theorem verified1988 : checkRange 1988 4 = true := rfl
private theorem half1988 : P200PureRanges.Between (fun i => check i = true) 1988 1992 := fun _ hl hu => checked_in_range verified1988 hl hu
private theorem verified1992 : checkRange 1992 4 = true := rfl
private theorem half1992 : P200PureRanges.Between (fun i => check i = true) 1992 1996 := fun _ hl hu => checked_in_range verified1992 hl hu
private theorem verified1996 : checkRange 1996 4 = true := rfl
private theorem half1996 : P200PureRanges.Between (fun i => check i = true) 1996 2000 := fun _ hl hu => checked_in_range verified1996 hl hu
private theorem verified2000 : checkRange 2000 4 = true := rfl
private theorem half2000 : P200PureRanges.Between (fun i => check i = true) 2000 2004 := fun _ hl hu => checked_in_range verified2000 hl hu
private theorem verified2004 : checkRange 2004 4 = true := rfl
private theorem half2004 : P200PureRanges.Between (fun i => check i = true) 2004 2008 := fun _ hl hu => checked_in_range verified2004 hl hu
private theorem verified2008 : checkRange 2008 4 = true := rfl
private theorem half2008 : P200PureRanges.Between (fun i => check i = true) 2008 2012 := fun _ hl hu => checked_in_range verified2008 hl hu
private theorem verified2012 : checkRange 2012 4 = true := rfl
private theorem half2012 : P200PureRanges.Between (fun i => check i = true) 2012 2016 := fun _ hl hu => checked_in_range verified2012 hl hu
theorem block1968 : P200PureRanges.Between (fun i => check i = true) 1968 2016 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1968 (P200PureRanges.join half1972 half1976)) (P200PureRanges.join half1980 (P200PureRanges.join half1984 half1988))) (P200PureRanges.join (P200PureRanges.join half1992 (P200PureRanges.join half1996 half2000)) (P200PureRanges.join half2004 (P200PureRanges.join half2008 half2012))))
end P200.ArithmeticReturn.Pure
