module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified0 : checkRange 0 4 = true := rfl
private theorem half0 : P199PureRanges.Between (fun i => check i = true) 0 4 := fun _ hl hu => checked_in_range verified0 hl hu
private theorem verified4 : checkRange 4 4 = true := rfl
private theorem half4 : P199PureRanges.Between (fun i => check i = true) 4 8 := fun _ hl hu => checked_in_range verified4 hl hu
private theorem verified8 : checkRange 8 4 = true := rfl
private theorem half8 : P199PureRanges.Between (fun i => check i = true) 8 12 := fun _ hl hu => checked_in_range verified8 hl hu
private theorem verified12 : checkRange 12 4 = true := rfl
private theorem half12 : P199PureRanges.Between (fun i => check i = true) 12 16 := fun _ hl hu => checked_in_range verified12 hl hu
private theorem verified16 : checkRange 16 4 = true := rfl
private theorem half16 : P199PureRanges.Between (fun i => check i = true) 16 20 := fun _ hl hu => checked_in_range verified16 hl hu
private theorem verified20 : checkRange 20 4 = true := rfl
private theorem half20 : P199PureRanges.Between (fun i => check i = true) 20 24 := fun _ hl hu => checked_in_range verified20 hl hu
private theorem verified24 : checkRange 24 4 = true := rfl
private theorem half24 : P199PureRanges.Between (fun i => check i = true) 24 28 := fun _ hl hu => checked_in_range verified24 hl hu
private theorem verified28 : checkRange 28 4 = true := rfl
private theorem half28 : P199PureRanges.Between (fun i => check i = true) 28 32 := fun _ hl hu => checked_in_range verified28 hl hu
private theorem verified32 : checkRange 32 4 = true := rfl
private theorem half32 : P199PureRanges.Between (fun i => check i = true) 32 36 := fun _ hl hu => checked_in_range verified32 hl hu
private theorem verified36 : checkRange 36 4 = true := rfl
private theorem half36 : P199PureRanges.Between (fun i => check i = true) 36 40 := fun _ hl hu => checked_in_range verified36 hl hu
private theorem verified40 : checkRange 40 4 = true := rfl
private theorem half40 : P199PureRanges.Between (fun i => check i = true) 40 44 := fun _ hl hu => checked_in_range verified40 hl hu
private theorem verified44 : checkRange 44 4 = true := rfl
private theorem half44 : P199PureRanges.Between (fun i => check i = true) 44 48 := fun _ hl hu => checked_in_range verified44 hl hu
theorem block0 : P199PureRanges.Between (fun i => check i = true) 0 48 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half0 (P199PureRanges.join half4 half8)) (P199PureRanges.join half12 (P199PureRanges.join half16 half20))) (P199PureRanges.join (P199PureRanges.join half24 (P199PureRanges.join half28 half32)) (P199PureRanges.join half36 (P199PureRanges.join half40 half44))))
end P199.ArithmeticReturn.Pure
