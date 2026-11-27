module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1056 : checkRange 1056 2 = true := rfl
private theorem half1056 : P199PureRanges.Between (fun i => check i = true) 1056 1058 := fun _ hl hu => checked_in_range verified1056 hl hu
private theorem verified1058 : checkRange 1058 2 = true := rfl
private theorem half1058 : P199PureRanges.Between (fun i => check i = true) 1058 1060 := fun _ hl hu => checked_in_range verified1058 hl hu
private theorem verified1060 : checkRange 1060 2 = true := rfl
private theorem half1060 : P199PureRanges.Between (fun i => check i = true) 1060 1062 := fun _ hl hu => checked_in_range verified1060 hl hu
private theorem verified1062 : checkRange 1062 2 = true := rfl
private theorem half1062 : P199PureRanges.Between (fun i => check i = true) 1062 1064 := fun _ hl hu => checked_in_range verified1062 hl hu
private theorem verified1064 : checkRange 1064 2 = true := rfl
private theorem half1064 : P199PureRanges.Between (fun i => check i = true) 1064 1066 := fun _ hl hu => checked_in_range verified1064 hl hu
private theorem verified1066 : checkRange 1066 2 = true := rfl
private theorem half1066 : P199PureRanges.Between (fun i => check i = true) 1066 1068 := fun _ hl hu => checked_in_range verified1066 hl hu
private theorem verified1068 : checkRange 1068 2 = true := rfl
private theorem half1068 : P199PureRanges.Between (fun i => check i = true) 1068 1070 := fun _ hl hu => checked_in_range verified1068 hl hu
private theorem verified1070 : checkRange 1070 2 = true := rfl
private theorem half1070 : P199PureRanges.Between (fun i => check i = true) 1070 1072 := fun _ hl hu => checked_in_range verified1070 hl hu
private theorem verified1072 : checkRange 1072 2 = true := rfl
private theorem half1072 : P199PureRanges.Between (fun i => check i = true) 1072 1074 := fun _ hl hu => checked_in_range verified1072 hl hu
private theorem verified1074 : checkRange 1074 2 = true := rfl
private theorem half1074 : P199PureRanges.Between (fun i => check i = true) 1074 1076 := fun _ hl hu => checked_in_range verified1074 hl hu
private theorem verified1076 : checkRange 1076 2 = true := rfl
private theorem half1076 : P199PureRanges.Between (fun i => check i = true) 1076 1078 := fun _ hl hu => checked_in_range verified1076 hl hu
private theorem verified1078 : checkRange 1078 2 = true := rfl
private theorem half1078 : P199PureRanges.Between (fun i => check i = true) 1078 1080 := fun _ hl hu => checked_in_range verified1078 hl hu
private theorem verified1080 : checkRange 1080 2 = true := rfl
private theorem half1080 : P199PureRanges.Between (fun i => check i = true) 1080 1082 := fun _ hl hu => checked_in_range verified1080 hl hu
private theorem verified1082 : checkRange 1082 2 = true := rfl
private theorem half1082 : P199PureRanges.Between (fun i => check i = true) 1082 1084 := fun _ hl hu => checked_in_range verified1082 hl hu
private theorem verified1084 : checkRange 1084 2 = true := rfl
private theorem half1084 : P199PureRanges.Between (fun i => check i = true) 1084 1086 := fun _ hl hu => checked_in_range verified1084 hl hu
private theorem verified1086 : checkRange 1086 2 = true := rfl
private theorem half1086 : P199PureRanges.Between (fun i => check i = true) 1086 1088 := fun _ hl hu => checked_in_range verified1086 hl hu
private theorem verified1088 : checkRange 1088 2 = true := rfl
private theorem half1088 : P199PureRanges.Between (fun i => check i = true) 1088 1090 := fun _ hl hu => checked_in_range verified1088 hl hu
private theorem verified1090 : checkRange 1090 2 = true := rfl
private theorem half1090 : P199PureRanges.Between (fun i => check i = true) 1090 1092 := fun _ hl hu => checked_in_range verified1090 hl hu
private theorem verified1092 : checkRange 1092 2 = true := rfl
private theorem half1092 : P199PureRanges.Between (fun i => check i = true) 1092 1094 := fun _ hl hu => checked_in_range verified1092 hl hu
private theorem verified1094 : checkRange 1094 2 = true := rfl
private theorem half1094 : P199PureRanges.Between (fun i => check i = true) 1094 1096 := fun _ hl hu => checked_in_range verified1094 hl hu
private theorem verified1096 : checkRange 1096 2 = true := rfl
private theorem half1096 : P199PureRanges.Between (fun i => check i = true) 1096 1098 := fun _ hl hu => checked_in_range verified1096 hl hu
private theorem verified1098 : checkRange 1098 2 = true := rfl
private theorem half1098 : P199PureRanges.Between (fun i => check i = true) 1098 1100 := fun _ hl hu => checked_in_range verified1098 hl hu
private theorem verified1100 : checkRange 1100 2 = true := rfl
private theorem half1100 : P199PureRanges.Between (fun i => check i = true) 1100 1102 := fun _ hl hu => checked_in_range verified1100 hl hu
private theorem verified1102 : checkRange 1102 2 = true := rfl
private theorem half1102 : P199PureRanges.Between (fun i => check i = true) 1102 1104 := fun _ hl hu => checked_in_range verified1102 hl hu
theorem block1056 : P199PureRanges.Between (fun i => check i = true) 1056 1104 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1056 (P199PureRanges.join half1058 half1060)) (P199PureRanges.join half1062 (P199PureRanges.join half1064 half1066))) (P199PureRanges.join (P199PureRanges.join half1068 (P199PureRanges.join half1070 half1072)) (P199PureRanges.join half1074 (P199PureRanges.join half1076 half1078)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1080 (P199PureRanges.join half1082 half1084)) (P199PureRanges.join half1086 (P199PureRanges.join half1088 half1090))) (P199PureRanges.join (P199PureRanges.join half1092 (P199PureRanges.join half1094 half1096)) (P199PureRanges.join half1098 (P199PureRanges.join half1100 half1102)))))
end P199.FiniteCarry.Pure
