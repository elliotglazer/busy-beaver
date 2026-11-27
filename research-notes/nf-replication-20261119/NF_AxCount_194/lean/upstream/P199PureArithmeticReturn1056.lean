module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1056 : checkRange 1056 4 = true := rfl
private theorem half1056 : P199PureRanges.Between (fun i => check i = true) 1056 1060 := fun _ hl hu => checked_in_range verified1056 hl hu
private theorem verified1060 : checkRange 1060 4 = true := rfl
private theorem half1060 : P199PureRanges.Between (fun i => check i = true) 1060 1064 := fun _ hl hu => checked_in_range verified1060 hl hu
private theorem verified1064 : checkRange 1064 4 = true := rfl
private theorem half1064 : P199PureRanges.Between (fun i => check i = true) 1064 1068 := fun _ hl hu => checked_in_range verified1064 hl hu
private theorem verified1068 : checkRange 1068 4 = true := rfl
private theorem half1068 : P199PureRanges.Between (fun i => check i = true) 1068 1072 := fun _ hl hu => checked_in_range verified1068 hl hu
private theorem verified1072 : checkRange 1072 4 = true := rfl
private theorem half1072 : P199PureRanges.Between (fun i => check i = true) 1072 1076 := fun _ hl hu => checked_in_range verified1072 hl hu
private theorem verified1076 : checkRange 1076 4 = true := rfl
private theorem half1076 : P199PureRanges.Between (fun i => check i = true) 1076 1080 := fun _ hl hu => checked_in_range verified1076 hl hu
private theorem verified1080 : checkRange 1080 4 = true := rfl
private theorem half1080 : P199PureRanges.Between (fun i => check i = true) 1080 1084 := fun _ hl hu => checked_in_range verified1080 hl hu
private theorem verified1084 : checkRange 1084 4 = true := rfl
private theorem half1084 : P199PureRanges.Between (fun i => check i = true) 1084 1088 := fun _ hl hu => checked_in_range verified1084 hl hu
private theorem verified1088 : checkRange 1088 4 = true := rfl
private theorem half1088 : P199PureRanges.Between (fun i => check i = true) 1088 1092 := fun _ hl hu => checked_in_range verified1088 hl hu
private theorem verified1092 : checkRange 1092 4 = true := rfl
private theorem half1092 : P199PureRanges.Between (fun i => check i = true) 1092 1096 := fun _ hl hu => checked_in_range verified1092 hl hu
private theorem verified1096 : checkRange 1096 4 = true := rfl
private theorem half1096 : P199PureRanges.Between (fun i => check i = true) 1096 1100 := fun _ hl hu => checked_in_range verified1096 hl hu
private theorem verified1100 : checkRange 1100 4 = true := rfl
private theorem half1100 : P199PureRanges.Between (fun i => check i = true) 1100 1104 := fun _ hl hu => checked_in_range verified1100 hl hu
theorem block1056 : P199PureRanges.Between (fun i => check i = true) 1056 1104 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1056 (P199PureRanges.join half1060 half1064)) (P199PureRanges.join half1068 (P199PureRanges.join half1072 half1076))) (P199PureRanges.join (P199PureRanges.join half1080 (P199PureRanges.join half1084 half1088)) (P199PureRanges.join half1092 (P199PureRanges.join half1096 half1100))))
end P199.ArithmeticReturn.Pure
