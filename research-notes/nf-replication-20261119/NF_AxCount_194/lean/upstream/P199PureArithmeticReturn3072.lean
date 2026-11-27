module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified3072 : checkRange 3072 4 = true := rfl
private theorem half3072 : P199PureRanges.Between (fun i => check i = true) 3072 3076 := fun _ hl hu => checked_in_range verified3072 hl hu
private theorem verified3076 : checkRange 3076 4 = true := rfl
private theorem half3076 : P199PureRanges.Between (fun i => check i = true) 3076 3080 := fun _ hl hu => checked_in_range verified3076 hl hu
private theorem verified3080 : checkRange 3080 4 = true := rfl
private theorem half3080 : P199PureRanges.Between (fun i => check i = true) 3080 3084 := fun _ hl hu => checked_in_range verified3080 hl hu
private theorem verified3084 : checkRange 3084 4 = true := rfl
private theorem half3084 : P199PureRanges.Between (fun i => check i = true) 3084 3088 := fun _ hl hu => checked_in_range verified3084 hl hu
private theorem verified3088 : checkRange 3088 4 = true := rfl
private theorem half3088 : P199PureRanges.Between (fun i => check i = true) 3088 3092 := fun _ hl hu => checked_in_range verified3088 hl hu
private theorem verified3092 : checkRange 3092 4 = true := rfl
private theorem half3092 : P199PureRanges.Between (fun i => check i = true) 3092 3096 := fun _ hl hu => checked_in_range verified3092 hl hu
private theorem verified3096 : checkRange 3096 4 = true := rfl
private theorem half3096 : P199PureRanges.Between (fun i => check i = true) 3096 3100 := fun _ hl hu => checked_in_range verified3096 hl hu
private theorem verified3100 : checkRange 3100 4 = true := rfl
private theorem half3100 : P199PureRanges.Between (fun i => check i = true) 3100 3104 := fun _ hl hu => checked_in_range verified3100 hl hu
private theorem verified3104 : checkRange 3104 4 = true := rfl
private theorem half3104 : P199PureRanges.Between (fun i => check i = true) 3104 3108 := fun _ hl hu => checked_in_range verified3104 hl hu
private theorem verified3108 : checkRange 3108 4 = true := rfl
private theorem half3108 : P199PureRanges.Between (fun i => check i = true) 3108 3112 := fun _ hl hu => checked_in_range verified3108 hl hu
private theorem verified3112 : checkRange 3112 4 = true := rfl
private theorem half3112 : P199PureRanges.Between (fun i => check i = true) 3112 3116 := fun _ hl hu => checked_in_range verified3112 hl hu
private theorem verified3116 : checkRange 3116 4 = true := rfl
private theorem half3116 : P199PureRanges.Between (fun i => check i = true) 3116 3120 := fun _ hl hu => checked_in_range verified3116 hl hu
theorem block3072 : P199PureRanges.Between (fun i => check i = true) 3072 3120 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3072 (P199PureRanges.join half3076 half3080)) (P199PureRanges.join half3084 (P199PureRanges.join half3088 half3092))) (P199PureRanges.join (P199PureRanges.join half3096 (P199PureRanges.join half3100 half3104)) (P199PureRanges.join half3108 (P199PureRanges.join half3112 half3116))))
end P199.ArithmeticReturn.Pure
