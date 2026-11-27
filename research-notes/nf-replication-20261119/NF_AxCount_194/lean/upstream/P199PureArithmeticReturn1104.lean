module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1104 : checkRange 1104 4 = true := rfl
private theorem half1104 : P199PureRanges.Between (fun i => check i = true) 1104 1108 := fun _ hl hu => checked_in_range verified1104 hl hu
private theorem verified1108 : checkRange 1108 4 = true := rfl
private theorem half1108 : P199PureRanges.Between (fun i => check i = true) 1108 1112 := fun _ hl hu => checked_in_range verified1108 hl hu
private theorem verified1112 : checkRange 1112 4 = true := rfl
private theorem half1112 : P199PureRanges.Between (fun i => check i = true) 1112 1116 := fun _ hl hu => checked_in_range verified1112 hl hu
private theorem verified1116 : checkRange 1116 4 = true := rfl
private theorem half1116 : P199PureRanges.Between (fun i => check i = true) 1116 1120 := fun _ hl hu => checked_in_range verified1116 hl hu
private theorem verified1120 : checkRange 1120 4 = true := rfl
private theorem half1120 : P199PureRanges.Between (fun i => check i = true) 1120 1124 := fun _ hl hu => checked_in_range verified1120 hl hu
private theorem verified1124 : checkRange 1124 4 = true := rfl
private theorem half1124 : P199PureRanges.Between (fun i => check i = true) 1124 1128 := fun _ hl hu => checked_in_range verified1124 hl hu
private theorem verified1128 : checkRange 1128 4 = true := rfl
private theorem half1128 : P199PureRanges.Between (fun i => check i = true) 1128 1132 := fun _ hl hu => checked_in_range verified1128 hl hu
private theorem verified1132 : checkRange 1132 4 = true := rfl
private theorem half1132 : P199PureRanges.Between (fun i => check i = true) 1132 1136 := fun _ hl hu => checked_in_range verified1132 hl hu
private theorem verified1136 : checkRange 1136 4 = true := rfl
private theorem half1136 : P199PureRanges.Between (fun i => check i = true) 1136 1140 := fun _ hl hu => checked_in_range verified1136 hl hu
private theorem verified1140 : checkRange 1140 4 = true := rfl
private theorem half1140 : P199PureRanges.Between (fun i => check i = true) 1140 1144 := fun _ hl hu => checked_in_range verified1140 hl hu
private theorem verified1144 : checkRange 1144 4 = true := rfl
private theorem half1144 : P199PureRanges.Between (fun i => check i = true) 1144 1148 := fun _ hl hu => checked_in_range verified1144 hl hu
private theorem verified1148 : checkRange 1148 4 = true := rfl
private theorem half1148 : P199PureRanges.Between (fun i => check i = true) 1148 1152 := fun _ hl hu => checked_in_range verified1148 hl hu
theorem block1104 : P199PureRanges.Between (fun i => check i = true) 1104 1152 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1104 (P199PureRanges.join half1108 half1112)) (P199PureRanges.join half1116 (P199PureRanges.join half1120 half1124))) (P199PureRanges.join (P199PureRanges.join half1128 (P199PureRanges.join half1132 half1136)) (P199PureRanges.join half1140 (P199PureRanges.join half1144 half1148))))
end P199.ArithmeticReturn.Pure
