module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified4032 : checkRange 4032 2 = true := rfl
private theorem half4032 : P199PureRanges.Between (fun i => check i = true) 4032 4034 := fun _ hl hu => checked_in_range verified4032 hl hu
private theorem verified4034 : checkRange 4034 2 = true := rfl
private theorem half4034 : P199PureRanges.Between (fun i => check i = true) 4034 4036 := fun _ hl hu => checked_in_range verified4034 hl hu
private theorem verified4036 : checkRange 4036 2 = true := rfl
private theorem half4036 : P199PureRanges.Between (fun i => check i = true) 4036 4038 := fun _ hl hu => checked_in_range verified4036 hl hu
private theorem verified4038 : checkRange 4038 2 = true := rfl
private theorem half4038 : P199PureRanges.Between (fun i => check i = true) 4038 4040 := fun _ hl hu => checked_in_range verified4038 hl hu
private theorem verified4040 : checkRange 4040 2 = true := rfl
private theorem half4040 : P199PureRanges.Between (fun i => check i = true) 4040 4042 := fun _ hl hu => checked_in_range verified4040 hl hu
private theorem verified4042 : checkRange 4042 2 = true := rfl
private theorem half4042 : P199PureRanges.Between (fun i => check i = true) 4042 4044 := fun _ hl hu => checked_in_range verified4042 hl hu
private theorem verified4044 : checkRange 4044 2 = true := rfl
private theorem half4044 : P199PureRanges.Between (fun i => check i = true) 4044 4046 := fun _ hl hu => checked_in_range verified4044 hl hu
private theorem verified4046 : checkRange 4046 2 = true := rfl
private theorem half4046 : P199PureRanges.Between (fun i => check i = true) 4046 4048 := fun _ hl hu => checked_in_range verified4046 hl hu
private theorem verified4048 : checkRange 4048 2 = true := rfl
private theorem half4048 : P199PureRanges.Between (fun i => check i = true) 4048 4050 := fun _ hl hu => checked_in_range verified4048 hl hu
private theorem verified4050 : checkRange 4050 2 = true := rfl
private theorem half4050 : P199PureRanges.Between (fun i => check i = true) 4050 4052 := fun _ hl hu => checked_in_range verified4050 hl hu
private theorem verified4052 : checkRange 4052 2 = true := rfl
private theorem half4052 : P199PureRanges.Between (fun i => check i = true) 4052 4054 := fun _ hl hu => checked_in_range verified4052 hl hu
private theorem verified4054 : checkRange 4054 2 = true := rfl
private theorem half4054 : P199PureRanges.Between (fun i => check i = true) 4054 4056 := fun _ hl hu => checked_in_range verified4054 hl hu
private theorem verified4056 : checkRange 4056 2 = true := rfl
private theorem half4056 : P199PureRanges.Between (fun i => check i = true) 4056 4058 := fun _ hl hu => checked_in_range verified4056 hl hu
private theorem verified4058 : checkRange 4058 2 = true := rfl
private theorem half4058 : P199PureRanges.Between (fun i => check i = true) 4058 4060 := fun _ hl hu => checked_in_range verified4058 hl hu
private theorem verified4060 : checkRange 4060 2 = true := rfl
private theorem half4060 : P199PureRanges.Between (fun i => check i = true) 4060 4062 := fun _ hl hu => checked_in_range verified4060 hl hu
private theorem verified4062 : checkRange 4062 2 = true := rfl
private theorem half4062 : P199PureRanges.Between (fun i => check i = true) 4062 4064 := fun _ hl hu => checked_in_range verified4062 hl hu
private theorem verified4064 : checkRange 4064 2 = true := rfl
private theorem half4064 : P199PureRanges.Between (fun i => check i = true) 4064 4066 := fun _ hl hu => checked_in_range verified4064 hl hu
private theorem verified4066 : checkRange 4066 2 = true := rfl
private theorem half4066 : P199PureRanges.Between (fun i => check i = true) 4066 4068 := fun _ hl hu => checked_in_range verified4066 hl hu
private theorem verified4068 : checkRange 4068 2 = true := rfl
private theorem half4068 : P199PureRanges.Between (fun i => check i = true) 4068 4070 := fun _ hl hu => checked_in_range verified4068 hl hu
private theorem verified4070 : checkRange 4070 2 = true := rfl
private theorem half4070 : P199PureRanges.Between (fun i => check i = true) 4070 4072 := fun _ hl hu => checked_in_range verified4070 hl hu
private theorem verified4072 : checkRange 4072 2 = true := rfl
private theorem half4072 : P199PureRanges.Between (fun i => check i = true) 4072 4074 := fun _ hl hu => checked_in_range verified4072 hl hu
private theorem verified4074 : checkRange 4074 2 = true := rfl
private theorem half4074 : P199PureRanges.Between (fun i => check i = true) 4074 4076 := fun _ hl hu => checked_in_range verified4074 hl hu
private theorem verified4076 : checkRange 4076 2 = true := rfl
private theorem half4076 : P199PureRanges.Between (fun i => check i = true) 4076 4078 := fun _ hl hu => checked_in_range verified4076 hl hu
private theorem verified4078 : checkRange 4078 2 = true := rfl
private theorem half4078 : P199PureRanges.Between (fun i => check i = true) 4078 4080 := fun _ hl hu => checked_in_range verified4078 hl hu
theorem block4032 : P199PureRanges.Between (fun i => check i = true) 4032 4080 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4032 (P199PureRanges.join half4034 half4036)) (P199PureRanges.join half4038 (P199PureRanges.join half4040 half4042))) (P199PureRanges.join (P199PureRanges.join half4044 (P199PureRanges.join half4046 half4048)) (P199PureRanges.join half4050 (P199PureRanges.join half4052 half4054)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4056 (P199PureRanges.join half4058 half4060)) (P199PureRanges.join half4062 (P199PureRanges.join half4064 half4066))) (P199PureRanges.join (P199PureRanges.join half4068 (P199PureRanges.join half4070 half4072)) (P199PureRanges.join half4074 (P199PureRanges.join half4076 half4078)))))
end P199.FiniteCarry.Pure
