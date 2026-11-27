module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1008 : checkRange 1008 4 = true := rfl
private theorem half1008 : P200PureRanges.Between (fun i => check i = true) 1008 1012 := fun _ hl hu => checked_in_range verified1008 hl hu
private theorem verified1012 : checkRange 1012 4 = true := rfl
private theorem half1012 : P200PureRanges.Between (fun i => check i = true) 1012 1016 := fun _ hl hu => checked_in_range verified1012 hl hu
private theorem verified1016 : checkRange 1016 4 = true := rfl
private theorem half1016 : P200PureRanges.Between (fun i => check i = true) 1016 1020 := fun _ hl hu => checked_in_range verified1016 hl hu
private theorem verified1020 : checkRange 1020 4 = true := rfl
private theorem half1020 : P200PureRanges.Between (fun i => check i = true) 1020 1024 := fun _ hl hu => checked_in_range verified1020 hl hu
private theorem verified1024 : checkRange 1024 4 = true := rfl
private theorem half1024 : P200PureRanges.Between (fun i => check i = true) 1024 1028 := fun _ hl hu => checked_in_range verified1024 hl hu
private theorem verified1028 : checkRange 1028 4 = true := rfl
private theorem half1028 : P200PureRanges.Between (fun i => check i = true) 1028 1032 := fun _ hl hu => checked_in_range verified1028 hl hu
private theorem verified1032 : checkRange 1032 4 = true := rfl
private theorem half1032 : P200PureRanges.Between (fun i => check i = true) 1032 1036 := fun _ hl hu => checked_in_range verified1032 hl hu
private theorem verified1036 : checkRange 1036 4 = true := rfl
private theorem half1036 : P200PureRanges.Between (fun i => check i = true) 1036 1040 := fun _ hl hu => checked_in_range verified1036 hl hu
private theorem verified1040 : checkRange 1040 4 = true := rfl
private theorem half1040 : P200PureRanges.Between (fun i => check i = true) 1040 1044 := fun _ hl hu => checked_in_range verified1040 hl hu
private theorem verified1044 : checkRange 1044 4 = true := rfl
private theorem half1044 : P200PureRanges.Between (fun i => check i = true) 1044 1048 := fun _ hl hu => checked_in_range verified1044 hl hu
private theorem verified1048 : checkRange 1048 4 = true := rfl
private theorem half1048 : P200PureRanges.Between (fun i => check i = true) 1048 1052 := fun _ hl hu => checked_in_range verified1048 hl hu
private theorem verified1052 : checkRange 1052 4 = true := rfl
private theorem half1052 : P200PureRanges.Between (fun i => check i = true) 1052 1056 := fun _ hl hu => checked_in_range verified1052 hl hu
theorem block1008 : P200PureRanges.Between (fun i => check i = true) 1008 1056 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1008 (P200PureRanges.join half1012 half1016)) (P200PureRanges.join half1020 (P200PureRanges.join half1024 half1028))) (P200PureRanges.join (P200PureRanges.join half1032 (P200PureRanges.join half1036 half1040)) (P200PureRanges.join half1044 (P200PureRanges.join half1048 half1052))))
end P200.ArithmeticReturn.Pure
