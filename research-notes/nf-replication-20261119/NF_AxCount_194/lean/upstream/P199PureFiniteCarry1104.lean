module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1104 : checkRange 1104 2 = true := rfl
private theorem half1104 : P199PureRanges.Between (fun i => check i = true) 1104 1106 := fun _ hl hu => checked_in_range verified1104 hl hu
private theorem verified1106 : checkRange 1106 2 = true := rfl
private theorem half1106 : P199PureRanges.Between (fun i => check i = true) 1106 1108 := fun _ hl hu => checked_in_range verified1106 hl hu
private theorem verified1108 : checkRange 1108 2 = true := rfl
private theorem half1108 : P199PureRanges.Between (fun i => check i = true) 1108 1110 := fun _ hl hu => checked_in_range verified1108 hl hu
private theorem verified1110 : checkRange 1110 2 = true := rfl
private theorem half1110 : P199PureRanges.Between (fun i => check i = true) 1110 1112 := fun _ hl hu => checked_in_range verified1110 hl hu
private theorem verified1112 : checkRange 1112 2 = true := rfl
private theorem half1112 : P199PureRanges.Between (fun i => check i = true) 1112 1114 := fun _ hl hu => checked_in_range verified1112 hl hu
private theorem verified1114 : checkRange 1114 2 = true := rfl
private theorem half1114 : P199PureRanges.Between (fun i => check i = true) 1114 1116 := fun _ hl hu => checked_in_range verified1114 hl hu
private theorem verified1116 : checkRange 1116 2 = true := rfl
private theorem half1116 : P199PureRanges.Between (fun i => check i = true) 1116 1118 := fun _ hl hu => checked_in_range verified1116 hl hu
private theorem verified1118 : checkRange 1118 2 = true := rfl
private theorem half1118 : P199PureRanges.Between (fun i => check i = true) 1118 1120 := fun _ hl hu => checked_in_range verified1118 hl hu
private theorem verified1120 : checkRange 1120 2 = true := rfl
private theorem half1120 : P199PureRanges.Between (fun i => check i = true) 1120 1122 := fun _ hl hu => checked_in_range verified1120 hl hu
private theorem verified1122 : checkRange 1122 2 = true := rfl
private theorem half1122 : P199PureRanges.Between (fun i => check i = true) 1122 1124 := fun _ hl hu => checked_in_range verified1122 hl hu
private theorem verified1124 : checkRange 1124 2 = true := rfl
private theorem half1124 : P199PureRanges.Between (fun i => check i = true) 1124 1126 := fun _ hl hu => checked_in_range verified1124 hl hu
private theorem verified1126 : checkRange 1126 2 = true := rfl
private theorem half1126 : P199PureRanges.Between (fun i => check i = true) 1126 1128 := fun _ hl hu => checked_in_range verified1126 hl hu
private theorem verified1128 : checkRange 1128 2 = true := rfl
private theorem half1128 : P199PureRanges.Between (fun i => check i = true) 1128 1130 := fun _ hl hu => checked_in_range verified1128 hl hu
private theorem verified1130 : checkRange 1130 2 = true := rfl
private theorem half1130 : P199PureRanges.Between (fun i => check i = true) 1130 1132 := fun _ hl hu => checked_in_range verified1130 hl hu
private theorem verified1132 : checkRange 1132 2 = true := rfl
private theorem half1132 : P199PureRanges.Between (fun i => check i = true) 1132 1134 := fun _ hl hu => checked_in_range verified1132 hl hu
private theorem verified1134 : checkRange 1134 2 = true := rfl
private theorem half1134 : P199PureRanges.Between (fun i => check i = true) 1134 1136 := fun _ hl hu => checked_in_range verified1134 hl hu
private theorem verified1136 : checkRange 1136 2 = true := rfl
private theorem half1136 : P199PureRanges.Between (fun i => check i = true) 1136 1138 := fun _ hl hu => checked_in_range verified1136 hl hu
private theorem verified1138 : checkRange 1138 2 = true := rfl
private theorem half1138 : P199PureRanges.Between (fun i => check i = true) 1138 1140 := fun _ hl hu => checked_in_range verified1138 hl hu
private theorem verified1140 : checkRange 1140 2 = true := rfl
private theorem half1140 : P199PureRanges.Between (fun i => check i = true) 1140 1142 := fun _ hl hu => checked_in_range verified1140 hl hu
private theorem verified1142 : checkRange 1142 2 = true := rfl
private theorem half1142 : P199PureRanges.Between (fun i => check i = true) 1142 1144 := fun _ hl hu => checked_in_range verified1142 hl hu
private theorem verified1144 : checkRange 1144 2 = true := rfl
private theorem half1144 : P199PureRanges.Between (fun i => check i = true) 1144 1146 := fun _ hl hu => checked_in_range verified1144 hl hu
private theorem verified1146 : checkRange 1146 2 = true := rfl
private theorem half1146 : P199PureRanges.Between (fun i => check i = true) 1146 1148 := fun _ hl hu => checked_in_range verified1146 hl hu
private theorem verified1148 : checkRange 1148 2 = true := rfl
private theorem half1148 : P199PureRanges.Between (fun i => check i = true) 1148 1150 := fun _ hl hu => checked_in_range verified1148 hl hu
private theorem verified1150 : checkRange 1150 2 = true := rfl
private theorem half1150 : P199PureRanges.Between (fun i => check i = true) 1150 1152 := fun _ hl hu => checked_in_range verified1150 hl hu
theorem block1104 : P199PureRanges.Between (fun i => check i = true) 1104 1152 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1104 (P199PureRanges.join half1106 half1108)) (P199PureRanges.join half1110 (P199PureRanges.join half1112 half1114))) (P199PureRanges.join (P199PureRanges.join half1116 (P199PureRanges.join half1118 half1120)) (P199PureRanges.join half1122 (P199PureRanges.join half1124 half1126)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1128 (P199PureRanges.join half1130 half1132)) (P199PureRanges.join half1134 (P199PureRanges.join half1136 half1138))) (P199PureRanges.join (P199PureRanges.join half1140 (P199PureRanges.join half1142 half1144)) (P199PureRanges.join half1146 (P199PureRanges.join half1148 half1150)))))
end P199.FiniteCarry.Pure
