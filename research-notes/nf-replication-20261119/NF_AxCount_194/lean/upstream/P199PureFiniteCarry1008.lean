module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1008 : checkRange 1008 2 = true := rfl
private theorem half1008 : P199PureRanges.Between (fun i => check i = true) 1008 1010 := fun _ hl hu => checked_in_range verified1008 hl hu
private theorem verified1010 : checkRange 1010 2 = true := rfl
private theorem half1010 : P199PureRanges.Between (fun i => check i = true) 1010 1012 := fun _ hl hu => checked_in_range verified1010 hl hu
private theorem verified1012 : checkRange 1012 2 = true := rfl
private theorem half1012 : P199PureRanges.Between (fun i => check i = true) 1012 1014 := fun _ hl hu => checked_in_range verified1012 hl hu
private theorem verified1014 : checkRange 1014 2 = true := rfl
private theorem half1014 : P199PureRanges.Between (fun i => check i = true) 1014 1016 := fun _ hl hu => checked_in_range verified1014 hl hu
private theorem verified1016 : checkRange 1016 2 = true := rfl
private theorem half1016 : P199PureRanges.Between (fun i => check i = true) 1016 1018 := fun _ hl hu => checked_in_range verified1016 hl hu
private theorem verified1018 : checkRange 1018 2 = true := rfl
private theorem half1018 : P199PureRanges.Between (fun i => check i = true) 1018 1020 := fun _ hl hu => checked_in_range verified1018 hl hu
private theorem verified1020 : checkRange 1020 2 = true := rfl
private theorem half1020 : P199PureRanges.Between (fun i => check i = true) 1020 1022 := fun _ hl hu => checked_in_range verified1020 hl hu
private theorem verified1022 : checkRange 1022 2 = true := rfl
private theorem half1022 : P199PureRanges.Between (fun i => check i = true) 1022 1024 := fun _ hl hu => checked_in_range verified1022 hl hu
private theorem verified1024 : checkRange 1024 2 = true := rfl
private theorem half1024 : P199PureRanges.Between (fun i => check i = true) 1024 1026 := fun _ hl hu => checked_in_range verified1024 hl hu
private theorem verified1026 : checkRange 1026 2 = true := rfl
private theorem half1026 : P199PureRanges.Between (fun i => check i = true) 1026 1028 := fun _ hl hu => checked_in_range verified1026 hl hu
private theorem verified1028 : checkRange 1028 2 = true := rfl
private theorem half1028 : P199PureRanges.Between (fun i => check i = true) 1028 1030 := fun _ hl hu => checked_in_range verified1028 hl hu
private theorem verified1030 : checkRange 1030 2 = true := rfl
private theorem half1030 : P199PureRanges.Between (fun i => check i = true) 1030 1032 := fun _ hl hu => checked_in_range verified1030 hl hu
private theorem verified1032 : checkRange 1032 2 = true := rfl
private theorem half1032 : P199PureRanges.Between (fun i => check i = true) 1032 1034 := fun _ hl hu => checked_in_range verified1032 hl hu
private theorem verified1034 : checkRange 1034 2 = true := rfl
private theorem half1034 : P199PureRanges.Between (fun i => check i = true) 1034 1036 := fun _ hl hu => checked_in_range verified1034 hl hu
private theorem verified1036 : checkRange 1036 2 = true := rfl
private theorem half1036 : P199PureRanges.Between (fun i => check i = true) 1036 1038 := fun _ hl hu => checked_in_range verified1036 hl hu
private theorem verified1038 : checkRange 1038 2 = true := rfl
private theorem half1038 : P199PureRanges.Between (fun i => check i = true) 1038 1040 := fun _ hl hu => checked_in_range verified1038 hl hu
private theorem verified1040 : checkRange 1040 2 = true := rfl
private theorem half1040 : P199PureRanges.Between (fun i => check i = true) 1040 1042 := fun _ hl hu => checked_in_range verified1040 hl hu
private theorem verified1042 : checkRange 1042 2 = true := rfl
private theorem half1042 : P199PureRanges.Between (fun i => check i = true) 1042 1044 := fun _ hl hu => checked_in_range verified1042 hl hu
private theorem verified1044 : checkRange 1044 2 = true := rfl
private theorem half1044 : P199PureRanges.Between (fun i => check i = true) 1044 1046 := fun _ hl hu => checked_in_range verified1044 hl hu
private theorem verified1046 : checkRange 1046 2 = true := rfl
private theorem half1046 : P199PureRanges.Between (fun i => check i = true) 1046 1048 := fun _ hl hu => checked_in_range verified1046 hl hu
private theorem verified1048 : checkRange 1048 2 = true := rfl
private theorem half1048 : P199PureRanges.Between (fun i => check i = true) 1048 1050 := fun _ hl hu => checked_in_range verified1048 hl hu
private theorem verified1050 : checkRange 1050 2 = true := rfl
private theorem half1050 : P199PureRanges.Between (fun i => check i = true) 1050 1052 := fun _ hl hu => checked_in_range verified1050 hl hu
private theorem verified1052 : checkRange 1052 2 = true := rfl
private theorem half1052 : P199PureRanges.Between (fun i => check i = true) 1052 1054 := fun _ hl hu => checked_in_range verified1052 hl hu
private theorem verified1054 : checkRange 1054 2 = true := rfl
private theorem half1054 : P199PureRanges.Between (fun i => check i = true) 1054 1056 := fun _ hl hu => checked_in_range verified1054 hl hu
theorem block1008 : P199PureRanges.Between (fun i => check i = true) 1008 1056 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1008 (P199PureRanges.join half1010 half1012)) (P199PureRanges.join half1014 (P199PureRanges.join half1016 half1018))) (P199PureRanges.join (P199PureRanges.join half1020 (P199PureRanges.join half1022 half1024)) (P199PureRanges.join half1026 (P199PureRanges.join half1028 half1030)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1032 (P199PureRanges.join half1034 half1036)) (P199PureRanges.join half1038 (P199PureRanges.join half1040 half1042))) (P199PureRanges.join (P199PureRanges.join half1044 (P199PureRanges.join half1046 half1048)) (P199PureRanges.join half1050 (P199PureRanges.join half1052 half1054)))))
end P199.FiniteCarry.Pure
