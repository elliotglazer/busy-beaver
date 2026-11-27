module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3072 : checkRange 3072 2 = true := rfl
private theorem half3072 : P199PureRanges.Between (fun i => check i = true) 3072 3074 := fun _ hl hu => checked_in_range verified3072 hl hu
private theorem verified3074 : checkRange 3074 2 = true := rfl
private theorem half3074 : P199PureRanges.Between (fun i => check i = true) 3074 3076 := fun _ hl hu => checked_in_range verified3074 hl hu
private theorem verified3076 : checkRange 3076 2 = true := rfl
private theorem half3076 : P199PureRanges.Between (fun i => check i = true) 3076 3078 := fun _ hl hu => checked_in_range verified3076 hl hu
private theorem verified3078 : checkRange 3078 2 = true := rfl
private theorem half3078 : P199PureRanges.Between (fun i => check i = true) 3078 3080 := fun _ hl hu => checked_in_range verified3078 hl hu
private theorem verified3080 : checkRange 3080 2 = true := rfl
private theorem half3080 : P199PureRanges.Between (fun i => check i = true) 3080 3082 := fun _ hl hu => checked_in_range verified3080 hl hu
private theorem verified3082 : checkRange 3082 2 = true := rfl
private theorem half3082 : P199PureRanges.Between (fun i => check i = true) 3082 3084 := fun _ hl hu => checked_in_range verified3082 hl hu
private theorem verified3084 : checkRange 3084 2 = true := rfl
private theorem half3084 : P199PureRanges.Between (fun i => check i = true) 3084 3086 := fun _ hl hu => checked_in_range verified3084 hl hu
private theorem verified3086 : checkRange 3086 2 = true := rfl
private theorem half3086 : P199PureRanges.Between (fun i => check i = true) 3086 3088 := fun _ hl hu => checked_in_range verified3086 hl hu
private theorem verified3088 : checkRange 3088 2 = true := rfl
private theorem half3088 : P199PureRanges.Between (fun i => check i = true) 3088 3090 := fun _ hl hu => checked_in_range verified3088 hl hu
private theorem verified3090 : checkRange 3090 2 = true := rfl
private theorem half3090 : P199PureRanges.Between (fun i => check i = true) 3090 3092 := fun _ hl hu => checked_in_range verified3090 hl hu
private theorem verified3092 : checkRange 3092 2 = true := rfl
private theorem half3092 : P199PureRanges.Between (fun i => check i = true) 3092 3094 := fun _ hl hu => checked_in_range verified3092 hl hu
private theorem verified3094 : checkRange 3094 2 = true := rfl
private theorem half3094 : P199PureRanges.Between (fun i => check i = true) 3094 3096 := fun _ hl hu => checked_in_range verified3094 hl hu
private theorem verified3096 : checkRange 3096 2 = true := rfl
private theorem half3096 : P199PureRanges.Between (fun i => check i = true) 3096 3098 := fun _ hl hu => checked_in_range verified3096 hl hu
private theorem verified3098 : checkRange 3098 2 = true := rfl
private theorem half3098 : P199PureRanges.Between (fun i => check i = true) 3098 3100 := fun _ hl hu => checked_in_range verified3098 hl hu
private theorem verified3100 : checkRange 3100 2 = true := rfl
private theorem half3100 : P199PureRanges.Between (fun i => check i = true) 3100 3102 := fun _ hl hu => checked_in_range verified3100 hl hu
private theorem verified3102 : checkRange 3102 2 = true := rfl
private theorem half3102 : P199PureRanges.Between (fun i => check i = true) 3102 3104 := fun _ hl hu => checked_in_range verified3102 hl hu
private theorem verified3104 : checkRange 3104 2 = true := rfl
private theorem half3104 : P199PureRanges.Between (fun i => check i = true) 3104 3106 := fun _ hl hu => checked_in_range verified3104 hl hu
private theorem verified3106 : checkRange 3106 2 = true := rfl
private theorem half3106 : P199PureRanges.Between (fun i => check i = true) 3106 3108 := fun _ hl hu => checked_in_range verified3106 hl hu
private theorem verified3108 : checkRange 3108 2 = true := rfl
private theorem half3108 : P199PureRanges.Between (fun i => check i = true) 3108 3110 := fun _ hl hu => checked_in_range verified3108 hl hu
private theorem verified3110 : checkRange 3110 2 = true := rfl
private theorem half3110 : P199PureRanges.Between (fun i => check i = true) 3110 3112 := fun _ hl hu => checked_in_range verified3110 hl hu
private theorem verified3112 : checkRange 3112 2 = true := rfl
private theorem half3112 : P199PureRanges.Between (fun i => check i = true) 3112 3114 := fun _ hl hu => checked_in_range verified3112 hl hu
private theorem verified3114 : checkRange 3114 2 = true := rfl
private theorem half3114 : P199PureRanges.Between (fun i => check i = true) 3114 3116 := fun _ hl hu => checked_in_range verified3114 hl hu
private theorem verified3116 : checkRange 3116 2 = true := rfl
private theorem half3116 : P199PureRanges.Between (fun i => check i = true) 3116 3118 := fun _ hl hu => checked_in_range verified3116 hl hu
private theorem verified3118 : checkRange 3118 2 = true := rfl
private theorem half3118 : P199PureRanges.Between (fun i => check i = true) 3118 3120 := fun _ hl hu => checked_in_range verified3118 hl hu
theorem block3072 : P199PureRanges.Between (fun i => check i = true) 3072 3120 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3072 (P199PureRanges.join half3074 half3076)) (P199PureRanges.join half3078 (P199PureRanges.join half3080 half3082))) (P199PureRanges.join (P199PureRanges.join half3084 (P199PureRanges.join half3086 half3088)) (P199PureRanges.join half3090 (P199PureRanges.join half3092 half3094)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3096 (P199PureRanges.join half3098 half3100)) (P199PureRanges.join half3102 (P199PureRanges.join half3104 half3106))) (P199PureRanges.join (P199PureRanges.join half3108 (P199PureRanges.join half3110 half3112)) (P199PureRanges.join half3114 (P199PureRanges.join half3116 half3118)))))
end P199.FiniteCarry.Pure
