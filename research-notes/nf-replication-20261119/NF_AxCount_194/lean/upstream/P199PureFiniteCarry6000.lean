module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified6000 : checkRange 6000 2 = true := rfl
private theorem half6000 : P199PureRanges.Between (fun i => check i = true) 6000 6002 := fun _ hl hu => checked_in_range verified6000 hl hu
private theorem verified6002 : checkRange 6002 2 = true := rfl
private theorem half6002 : P199PureRanges.Between (fun i => check i = true) 6002 6004 := fun _ hl hu => checked_in_range verified6002 hl hu
private theorem verified6004 : checkRange 6004 2 = true := rfl
private theorem half6004 : P199PureRanges.Between (fun i => check i = true) 6004 6006 := fun _ hl hu => checked_in_range verified6004 hl hu
private theorem verified6006 : checkRange 6006 2 = true := rfl
private theorem half6006 : P199PureRanges.Between (fun i => check i = true) 6006 6008 := fun _ hl hu => checked_in_range verified6006 hl hu
private theorem verified6008 : checkRange 6008 2 = true := rfl
private theorem half6008 : P199PureRanges.Between (fun i => check i = true) 6008 6010 := fun _ hl hu => checked_in_range verified6008 hl hu
private theorem verified6010 : checkRange 6010 2 = true := rfl
private theorem half6010 : P199PureRanges.Between (fun i => check i = true) 6010 6012 := fun _ hl hu => checked_in_range verified6010 hl hu
private theorem verified6012 : checkRange 6012 2 = true := rfl
private theorem half6012 : P199PureRanges.Between (fun i => check i = true) 6012 6014 := fun _ hl hu => checked_in_range verified6012 hl hu
private theorem verified6014 : checkRange 6014 2 = true := rfl
private theorem half6014 : P199PureRanges.Between (fun i => check i = true) 6014 6016 := fun _ hl hu => checked_in_range verified6014 hl hu
private theorem verified6016 : checkRange 6016 2 = true := rfl
private theorem half6016 : P199PureRanges.Between (fun i => check i = true) 6016 6018 := fun _ hl hu => checked_in_range verified6016 hl hu
private theorem verified6018 : checkRange 6018 2 = true := rfl
private theorem half6018 : P199PureRanges.Between (fun i => check i = true) 6018 6020 := fun _ hl hu => checked_in_range verified6018 hl hu
private theorem verified6020 : checkRange 6020 2 = true := rfl
private theorem half6020 : P199PureRanges.Between (fun i => check i = true) 6020 6022 := fun _ hl hu => checked_in_range verified6020 hl hu
private theorem verified6022 : checkRange 6022 2 = true := rfl
private theorem half6022 : P199PureRanges.Between (fun i => check i = true) 6022 6024 := fun _ hl hu => checked_in_range verified6022 hl hu
private theorem verified6024 : checkRange 6024 2 = true := rfl
private theorem half6024 : P199PureRanges.Between (fun i => check i = true) 6024 6026 := fun _ hl hu => checked_in_range verified6024 hl hu
private theorem verified6026 : checkRange 6026 2 = true := rfl
private theorem half6026 : P199PureRanges.Between (fun i => check i = true) 6026 6028 := fun _ hl hu => checked_in_range verified6026 hl hu
private theorem verified6028 : checkRange 6028 2 = true := rfl
private theorem half6028 : P199PureRanges.Between (fun i => check i = true) 6028 6030 := fun _ hl hu => checked_in_range verified6028 hl hu
private theorem verified6030 : checkRange 6030 2 = true := rfl
private theorem half6030 : P199PureRanges.Between (fun i => check i = true) 6030 6032 := fun _ hl hu => checked_in_range verified6030 hl hu
private theorem verified6032 : checkRange 6032 2 = true := rfl
private theorem half6032 : P199PureRanges.Between (fun i => check i = true) 6032 6034 := fun _ hl hu => checked_in_range verified6032 hl hu
private theorem verified6034 : checkRange 6034 2 = true := rfl
private theorem half6034 : P199PureRanges.Between (fun i => check i = true) 6034 6036 := fun _ hl hu => checked_in_range verified6034 hl hu
private theorem verified6036 : checkRange 6036 2 = true := rfl
private theorem half6036 : P199PureRanges.Between (fun i => check i = true) 6036 6038 := fun _ hl hu => checked_in_range verified6036 hl hu
private theorem verified6038 : checkRange 6038 2 = true := rfl
private theorem half6038 : P199PureRanges.Between (fun i => check i = true) 6038 6040 := fun _ hl hu => checked_in_range verified6038 hl hu
private theorem verified6040 : checkRange 6040 2 = true := rfl
private theorem half6040 : P199PureRanges.Between (fun i => check i = true) 6040 6042 := fun _ hl hu => checked_in_range verified6040 hl hu
private theorem verified6042 : checkRange 6042 2 = true := rfl
private theorem half6042 : P199PureRanges.Between (fun i => check i = true) 6042 6044 := fun _ hl hu => checked_in_range verified6042 hl hu
private theorem verified6044 : checkRange 6044 2 = true := rfl
private theorem half6044 : P199PureRanges.Between (fun i => check i = true) 6044 6046 := fun _ hl hu => checked_in_range verified6044 hl hu
private theorem verified6046 : checkRange 6046 2 = true := rfl
private theorem half6046 : P199PureRanges.Between (fun i => check i = true) 6046 6048 := fun _ hl hu => checked_in_range verified6046 hl hu
theorem block6000 : P199PureRanges.Between (fun i => check i = true) 6000 6048 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half6000 (P199PureRanges.join half6002 half6004)) (P199PureRanges.join half6006 (P199PureRanges.join half6008 half6010))) (P199PureRanges.join (P199PureRanges.join half6012 (P199PureRanges.join half6014 half6016)) (P199PureRanges.join half6018 (P199PureRanges.join half6020 half6022)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half6024 (P199PureRanges.join half6026 half6028)) (P199PureRanges.join half6030 (P199PureRanges.join half6032 half6034))) (P199PureRanges.join (P199PureRanges.join half6036 (P199PureRanges.join half6038 half6040)) (P199PureRanges.join half6042 (P199PureRanges.join half6044 half6046)))))
end P199.FiniteCarry.Pure
