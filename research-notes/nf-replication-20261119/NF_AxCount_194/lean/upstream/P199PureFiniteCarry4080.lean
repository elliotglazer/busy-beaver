module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified4080 : checkRange 4080 2 = true := rfl
private theorem half4080 : P199PureRanges.Between (fun i => check i = true) 4080 4082 := fun _ hl hu => checked_in_range verified4080 hl hu
private theorem verified4082 : checkRange 4082 2 = true := rfl
private theorem half4082 : P199PureRanges.Between (fun i => check i = true) 4082 4084 := fun _ hl hu => checked_in_range verified4082 hl hu
private theorem verified4084 : checkRange 4084 2 = true := rfl
private theorem half4084 : P199PureRanges.Between (fun i => check i = true) 4084 4086 := fun _ hl hu => checked_in_range verified4084 hl hu
private theorem verified4086 : checkRange 4086 2 = true := rfl
private theorem half4086 : P199PureRanges.Between (fun i => check i = true) 4086 4088 := fun _ hl hu => checked_in_range verified4086 hl hu
private theorem verified4088 : checkRange 4088 2 = true := rfl
private theorem half4088 : P199PureRanges.Between (fun i => check i = true) 4088 4090 := fun _ hl hu => checked_in_range verified4088 hl hu
private theorem verified4090 : checkRange 4090 2 = true := rfl
private theorem half4090 : P199PureRanges.Between (fun i => check i = true) 4090 4092 := fun _ hl hu => checked_in_range verified4090 hl hu
private theorem verified4092 : checkRange 4092 2 = true := rfl
private theorem half4092 : P199PureRanges.Between (fun i => check i = true) 4092 4094 := fun _ hl hu => checked_in_range verified4092 hl hu
private theorem verified4094 : checkRange 4094 2 = true := rfl
private theorem half4094 : P199PureRanges.Between (fun i => check i = true) 4094 4096 := fun _ hl hu => checked_in_range verified4094 hl hu
private theorem verified4096 : checkRange 4096 2 = true := rfl
private theorem half4096 : P199PureRanges.Between (fun i => check i = true) 4096 4098 := fun _ hl hu => checked_in_range verified4096 hl hu
private theorem verified4098 : checkRange 4098 2 = true := rfl
private theorem half4098 : P199PureRanges.Between (fun i => check i = true) 4098 4100 := fun _ hl hu => checked_in_range verified4098 hl hu
private theorem verified4100 : checkRange 4100 2 = true := rfl
private theorem half4100 : P199PureRanges.Between (fun i => check i = true) 4100 4102 := fun _ hl hu => checked_in_range verified4100 hl hu
private theorem verified4102 : checkRange 4102 2 = true := rfl
private theorem half4102 : P199PureRanges.Between (fun i => check i = true) 4102 4104 := fun _ hl hu => checked_in_range verified4102 hl hu
private theorem verified4104 : checkRange 4104 2 = true := rfl
private theorem half4104 : P199PureRanges.Between (fun i => check i = true) 4104 4106 := fun _ hl hu => checked_in_range verified4104 hl hu
private theorem verified4106 : checkRange 4106 2 = true := rfl
private theorem half4106 : P199PureRanges.Between (fun i => check i = true) 4106 4108 := fun _ hl hu => checked_in_range verified4106 hl hu
private theorem verified4108 : checkRange 4108 2 = true := rfl
private theorem half4108 : P199PureRanges.Between (fun i => check i = true) 4108 4110 := fun _ hl hu => checked_in_range verified4108 hl hu
private theorem verified4110 : checkRange 4110 2 = true := rfl
private theorem half4110 : P199PureRanges.Between (fun i => check i = true) 4110 4112 := fun _ hl hu => checked_in_range verified4110 hl hu
private theorem verified4112 : checkRange 4112 2 = true := rfl
private theorem half4112 : P199PureRanges.Between (fun i => check i = true) 4112 4114 := fun _ hl hu => checked_in_range verified4112 hl hu
private theorem verified4114 : checkRange 4114 2 = true := rfl
private theorem half4114 : P199PureRanges.Between (fun i => check i = true) 4114 4116 := fun _ hl hu => checked_in_range verified4114 hl hu
private theorem verified4116 : checkRange 4116 2 = true := rfl
private theorem half4116 : P199PureRanges.Between (fun i => check i = true) 4116 4118 := fun _ hl hu => checked_in_range verified4116 hl hu
private theorem verified4118 : checkRange 4118 2 = true := rfl
private theorem half4118 : P199PureRanges.Between (fun i => check i = true) 4118 4120 := fun _ hl hu => checked_in_range verified4118 hl hu
private theorem verified4120 : checkRange 4120 2 = true := rfl
private theorem half4120 : P199PureRanges.Between (fun i => check i = true) 4120 4122 := fun _ hl hu => checked_in_range verified4120 hl hu
private theorem verified4122 : checkRange 4122 2 = true := rfl
private theorem half4122 : P199PureRanges.Between (fun i => check i = true) 4122 4124 := fun _ hl hu => checked_in_range verified4122 hl hu
private theorem verified4124 : checkRange 4124 2 = true := rfl
private theorem half4124 : P199PureRanges.Between (fun i => check i = true) 4124 4126 := fun _ hl hu => checked_in_range verified4124 hl hu
private theorem verified4126 : checkRange 4126 2 = true := rfl
private theorem half4126 : P199PureRanges.Between (fun i => check i = true) 4126 4128 := fun _ hl hu => checked_in_range verified4126 hl hu
theorem block4080 : P199PureRanges.Between (fun i => check i = true) 4080 4128 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4080 (P199PureRanges.join half4082 half4084)) (P199PureRanges.join half4086 (P199PureRanges.join half4088 half4090))) (P199PureRanges.join (P199PureRanges.join half4092 (P199PureRanges.join half4094 half4096)) (P199PureRanges.join half4098 (P199PureRanges.join half4100 half4102)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4104 (P199PureRanges.join half4106 half4108)) (P199PureRanges.join half4110 (P199PureRanges.join half4112 half4114))) (P199PureRanges.join (P199PureRanges.join half4116 (P199PureRanges.join half4118 half4120)) (P199PureRanges.join half4122 (P199PureRanges.join half4124 half4126)))))
end P199.FiniteCarry.Pure
