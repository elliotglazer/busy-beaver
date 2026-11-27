module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified2976 : checkRange 2976 4 = true := rfl
private theorem half2976 : P200PureRanges.Between (fun i => check i = true) 2976 2980 := fun _ hl hu => checked_in_range verified2976 hl hu
private theorem verified2980 : checkRange 2980 4 = true := rfl
private theorem half2980 : P200PureRanges.Between (fun i => check i = true) 2980 2984 := fun _ hl hu => checked_in_range verified2980 hl hu
private theorem verified2984 : checkRange 2984 4 = true := rfl
private theorem half2984 : P200PureRanges.Between (fun i => check i = true) 2984 2988 := fun _ hl hu => checked_in_range verified2984 hl hu
private theorem verified2988 : checkRange 2988 4 = true := rfl
private theorem half2988 : P200PureRanges.Between (fun i => check i = true) 2988 2992 := fun _ hl hu => checked_in_range verified2988 hl hu
private theorem verified2992 : checkRange 2992 4 = true := rfl
private theorem half2992 : P200PureRanges.Between (fun i => check i = true) 2992 2996 := fun _ hl hu => checked_in_range verified2992 hl hu
private theorem verified2996 : checkRange 2996 4 = true := rfl
private theorem half2996 : P200PureRanges.Between (fun i => check i = true) 2996 3000 := fun _ hl hu => checked_in_range verified2996 hl hu
private theorem verified3000 : checkRange 3000 4 = true := rfl
private theorem half3000 : P200PureRanges.Between (fun i => check i = true) 3000 3004 := fun _ hl hu => checked_in_range verified3000 hl hu
private theorem verified3004 : checkRange 3004 4 = true := rfl
private theorem half3004 : P200PureRanges.Between (fun i => check i = true) 3004 3008 := fun _ hl hu => checked_in_range verified3004 hl hu
private theorem verified3008 : checkRange 3008 4 = true := rfl
private theorem half3008 : P200PureRanges.Between (fun i => check i = true) 3008 3012 := fun _ hl hu => checked_in_range verified3008 hl hu
private theorem verified3012 : checkRange 3012 4 = true := rfl
private theorem half3012 : P200PureRanges.Between (fun i => check i = true) 3012 3016 := fun _ hl hu => checked_in_range verified3012 hl hu
private theorem verified3016 : checkRange 3016 4 = true := rfl
private theorem half3016 : P200PureRanges.Between (fun i => check i = true) 3016 3020 := fun _ hl hu => checked_in_range verified3016 hl hu
private theorem verified3020 : checkRange 3020 4 = true := rfl
private theorem half3020 : P200PureRanges.Between (fun i => check i = true) 3020 3024 := fun _ hl hu => checked_in_range verified3020 hl hu
theorem block2976 : P200PureRanges.Between (fun i => check i = true) 2976 3024 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half2976 (P200PureRanges.join half2980 half2984)) (P200PureRanges.join half2988 (P200PureRanges.join half2992 half2996))) (P200PureRanges.join (P200PureRanges.join half3000 (P200PureRanges.join half3004 half3008)) (P200PureRanges.join half3012 (P200PureRanges.join half3016 half3020))))
end P200.ArithmeticReturn.Pure
